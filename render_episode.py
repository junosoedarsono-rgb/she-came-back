#!/usr/bin/env python3
"""
She Came Back at the Worst Time - cartoon episode renderer
==========================================================
Makes a finished 9:16 cartoon Reel (MP4) with:
  * bright cartoon characters (Ethan, Lily, Sophia) drawn by code
  * 3 different voices (free Microsoft neural voices through edge-tts)
  * lip sync, blinking, camera zooms, sound effects, music
  * large subtitles and the A / B / C vote screen

Run:   python render_episode.py --episode 1
Test:  python render_episode.py --episode 1 --preview     (small + fast)
Stills: python render_episode.py --episode 1 --stills     (PNG per scene)

To make Episode 2: copy the episode1() function, rename it episode2(),
change the scenes, and add it to the EPISODES dict near the bottom.
"""
import argparse
import asyncio
import bisect
import hashlib
import math
import os
import shutil
import subprocess
import sys
import urllib.request
import wave

import numpy as np
import skia

W, H, FPS, SR = 1080, 1920, 30, 44100
WORK = "work"
OUTDIR = "output"
RS = 1.0  # render scale (0.5 in --preview)

OUT = "#2B1730"  # cartoon outline colour
TF = None        # title font (set in load_font)


# ----------------------------------------------------------------------------
# small drawing helpers
# ----------------------------------------------------------------------------
def col(h, a=255):
    h = h.lstrip("#")
    return skia.Color(int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16), int(a))


def fill(c, a=255):
    return skia.Paint(AntiAlias=True, Color=col(c, a))


def stroke(c, w, a=255):
    return skia.Paint(AntiAlias=True, Color=col(c, a), Style=skia.Paint.kStroke_Style,
                      StrokeWidth=w, StrokeCap=skia.Paint.kRound_Cap,
                      StrokeJoin=skia.Paint.kRound_Join)


def lerp(a, b, t):
    return a + (b - a) * t


def clamp(v, a=0.0, b=1.0):
    return max(a, min(b, v))


def ease(t):
    t = clamp(t)
    return t * t * (3 - 2 * t)


def bounce(t):
    """pop-in curve: overshoots then settles"""
    t = clamp(t)
    return 1 + 2.2 * math.pow(t - 1, 3) + 1.2 * math.pow(t - 1, 2) if t < 1 else 1


def R(l, t, r, b):
    return skia.Rect.MakeLTRB(l, t, r, b)


def vgrad(y0, y1, c0, c1, x=0):
    return skia.GradientShader.MakeLinear([skia.Point(x, y0), skia.Point(x, y1)], [col(c0), col(c1)])


def grad_paint(y0, y1, c0, c1):
    p = skia.Paint(AntiAlias=True)
    p.setShader(vgrad(y0, y1, c0, c1))
    return p


def radial_paint(cx, cy, r, stops):
    p = skia.Paint(AntiAlias=True)
    p.setShader(skia.GradientShader.MakeRadial(
        skia.Point(cx, cy), r, [col(c, a) for c, a, _ in stops], [pos for _, _, pos in stops]))
    return p


def oval(cv, cx, cy, rx, ry, paint):
    cv.drawOval(R(cx - rx, cy - ry, cx + rx, cy + ry), paint)


def rrect(cv, l, t, r, b, rad, paint):
    cv.drawRoundRect(R(l, t, r, b), rad, rad, paint)


def load_font():
    global TF
    os.makedirs(WORK, exist_ok=True)
    path = os.path.join(WORK, "LilitaOne-Regular.ttf")
    url = "https://raw.githubusercontent.com/google/fonts/main/ofl/lilitaone/LilitaOne-Regular.ttf"
    if not os.path.exists(path):
        try:
            urllib.request.urlretrieve(url, path)
        except Exception as e:  # noqa
            print("Font download failed, using fallback font:", e)
    cands = [path, "/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf",
             "/usr/share/fonts/truetype/liberation/LiberationSans-Bold.ttf"]
    for p in cands:
        if os.path.exists(p):
            TF = skia.Typeface.MakeFromFile(p)
            if TF:
                return
    TF = skia.Typeface.MakeDefault()


def text(cv, s, x, y, size, color="#FFFFFF", outline=OUT, ow=0.2, align="center"):
    f = skia.Font(TF, size)
    w = f.measureText(s)
    if align == "center":
        x -= w / 2
    elif align == "right":
        x -= w
    if outline:
        cv.drawString(s, x, y, f, stroke(outline, size * ow))
    cv.drawString(s, x, y, f, fill(color))


def wrap(s, size, maxw):
    f = skia.Font(TF, size)
    lines, cur = [], ""
    for w in s.split():
        t = (cur + " " + w).strip()
        if f.measureText(t) <= maxw or not cur:
            cur = t
        else:
            lines.append(cur)
            cur = w
    lines.append(cur)
    return lines


def heart(cv, x, y, s, color="#FF4D8D", a=255):
    p = skia.Path()
    p.moveTo(0, 30)
    p.cubicTo(-62, -8, -34, -62, 0, -26)
    p.cubicTo(34, -62, 62, -8, 0, 30)
    cv.save()
    cv.translate(x, y)
    cv.scale(s, s)
    cv.drawPath(p, fill(color, a))
    cv.drawPath(p, stroke(OUT, 5, a))
    cv.restore()


def sparkle(cv, x, y, s, color="#FFF3A0", a=255):
    p = skia.Path()
    p.moveTo(0, -30)
    p.quadTo(4, -4, 30, 0)
    p.quadTo(4, 4, 0, 30)
    p.quadTo(-4, 4, -30, 0)
    p.quadTo(-4, -4, 0, -30)
    cv.save()
    cv.translate(x, y)
    cv.scale(s, s)
    cv.drawPath(p, fill(color, a))
    cv.restore()


# ----------------------------------------------------------------------------
# CHARACTERS
# ----------------------------------------------------------------------------
CHARS = {
    "ethan": dict(skin="#F2AA78", shade="#DB8D58", hair="#2A1710", hair_hi="#7A5143",
                  eye="#7B4318", blush="#FF7A6B", ph=0.0, name="ETHAN", tag="#2F80FF", girl=False),
    "lily": dict(skin="#FFD3B0", shade="#F2B08A", hair="#C98443", hair_hi="#F6CF93",
                 eye="#17A673", blush="#FF7C9C", ph=1.7, name="LILY", tag="#FFC400", girl=True),
    "sophia": dict(skin="#F4C6A3", shade="#DFA37E", hair="#17142A", hair_hi="#6F7BE8",
                   eye="#7A4DFF", blush="#FF7C9C", ph=3.1, name="SOPHIA", tag="#FF3D81", girl=True),
}

# li/lo = how far the eyelid covers the eye at the inner / outer end (px)
# bt = brow tilt (+ = inner end raised = sad/worried, - = angry)
EXPR = {
    "neutral": dict(eo=1.0, li=0, lo=0, by=-70, bt=0, pu=1.0, mouth="smile", blush=0.3),
    "happy": dict(eo=0.92, li=0, lo=0, by=-78, bt=-2, pu=1.05, mouth="grin", blush=0.7),
    "hopeful": dict(eo=1.0, li=0, lo=0, by=-80, bt=8, pu=1.1, mouth="grin", blush=0.7, sparkle=True),
    "smirk": dict(eo=0.95, li=8, lo=5, by=-70, bt=-3, pu=1.0, mouth="smirk", blush=0.4, asym=-14),
    "nervous": dict(eo=1.0, li=0, lo=0, by=-82, bt=16, pu=0.7, mouth="wobble", blush=0.8, sweat=True),
    "shocked": dict(eo=1.2, li=0, lo=0, by=-100, bt=4, pu=0.5, mouth="o", blush=0.2),
    "sad": dict(eo=0.9, li=0, lo=16, by=-72, bt=22, pu=1.15, mouth="frown", blush=0.2, tear=True),
    "hurt_smile": dict(eo=0.95, li=0, lo=14, by=-74, bt=20, pu=1.15, mouth="fake", blush=0.2, tear=True),
    "cold": dict(eo=0.82, li=14, lo=12, by=-66, bt=-4, pu=1.0, mouth="flat", blush=0.1),
    "soft": dict(eo=0.92, li=4, lo=10, by=-72, bt=12, pu=1.1, mouth="smile", blush=0.3),
    "angry": dict(eo=0.95, li=20, lo=0, by=-62, bt=-20, pu=0.9, mouth="frownt", blush=0.1),
    "hurt": dict(eo=1.0, li=0, lo=10, by=-76, bt=20, pu=1.0, mouth="frownt", blush=0.1, tear=True),
    "worried": dict(eo=1.05, li=0, lo=8, by=-84, bt=18, pu=0.8, mouth="wobble", blush=0.4, sweat=True),
    "flustered": dict(eo=0.9, li=0, lo=0, by=-78, bt=8, pu=1.15, mouth="smile", blush=1.0, hearts=True),
    "curious": dict(eo=1.1, li=0, lo=0, by=-90, bt=-4, pu=1.1, mouth="smile", blush=0.4, asym=-14),
    "laugh": dict(eo=1.0, li=0, lo=0, by=-80, bt=-2, pu=1.0, mouth="grin", blush=0.8, closed=True),
}


def blink_mult(t, ph):
    p = (t + ph * 1.37) % 3.3
    if p < 0.16:
        return abs(p - 0.08) / 0.08 * 0.9 + 0.1
    return 1.0


def hair_wave(t, ph, amp=1.0):
    return math.sin(t * 2.0 + ph) * 8 * amp


def draw_char(cv, who, x, y, s, expr, talk, t, look=0.0, tilt=0.0):
    C = CHARS[who]
    E = EXPR[expr]
    cv.save()
    bob = math.sin(t * 2.2 + C["ph"]) * 6 * s
    cv.translate(x, y + bob)
    cv.scale(s, s)
    cv.rotate(math.sin(t * 1.3 + C["ph"]) * 1.2 + tilt)

    back_hair(cv, who, C, t)
    ears(cv, C)
    body(cv, who, C)
    head(cv, C, E)
    face(cv, who, C, E, talk, t, look)
    front_hair(cv, who, C, E, t)
    extras(cv, C, E, t)
    cv.restore()


def back_hair(cv, who, C, t):
    p = fill(C["hair"])
    o = stroke(OUT, 6)
    if who == "ethan":
        path = skia.Path()
        path.addOval(R(-168, -212, 168, 60))
        cv.drawPath(path, p)
    elif who == "lily":
        # ponytail
        sw = hair_wave(t, C["ph"], 1.5)
        tail = skia.Path()
        tail.moveTo(70, -190)
        tail.cubicTo(250, -230, 330 + sw, -40, 270 + sw, 150)
        tail.cubicTo(262 + sw, 250, 230 + sw, 330, 200 + sw * 1.3, 380)
        tail.cubicTo(165 + sw, 300, 140, 160, 120, 40)
        tail.close()
        cv.drawPath(tail, p)
        cv.drawPath(tail, o)
        hi = skia.Path()
        hi.moveTo(205, -150)
        hi.cubicTo(300 + sw, -120, 290 + sw, 20, 255 + sw, 150)
        cv.drawPath(hi, stroke(C["hair_hi"], 12, 200))
        # back of head hair
        bk = skia.Path()
        bk.addRoundRect(R(-180, -200, 180, 230), 120, 120)
        cv.drawPath(bk, p)
        cv.drawPath(bk, o)
    else:  # sophia: long straight hair
        bk = skia.Path()
        bk.moveTo(-190, -30)
        bk.cubicTo(-215, -230, 215, -230, 190, -30)
        bk.lineTo(215, 430)
        bk.quadTo(0, 470, -215, 430)
        bk.close()
        cv.drawPath(bk, p)
        cv.drawPath(bk, o)


def ears(cv, C):
    for sx in (-1, 1):
        oval(cv, sx * 148, 22, 28, 38, fill(C["skin"]))
        oval(cv, sx * 148, 22, 28, 38, stroke(OUT, 6))
        oval(cv, sx * 150, 24, 12, 18, fill(C["shade"]))


def body(cv, who, C):
    # neck
    rrect(cv, -46, 100, 46, 210, 24, fill(C["shade"]))
    torso = skia.Path()
    torso.moveTo(-260, 1000)
    torso.lineTo(-260, 340)
    torso.cubicTo(-250, 230, -150, 180, -62, 168)
    torso.lineTo(62, 168)
    torso.cubicTo(150, 180, 250, 230, 260, 340)
    torso.lineTo(260, 1000)
    torso.close()
    if who == "ethan":
        cv.drawPath(torso, fill("#2F80FF"))
        # orange jersey in the middle
        j = skia.Path()
        j.moveTo(-92, 172)
        j.lineTo(92, 172)
        j.lineTo(100, 1000)
        j.lineTo(-100, 1000)
        j.close()
        cv.drawPath(j, fill("#FF8A1F"))
        v = skia.Path()
        v.moveTo(-70, 172)
        v.lineTo(70, 172)
        v.lineTo(0, 275)
        v.close()
        cv.drawPath(v, fill(C["skin"]))
        cv.drawPath(v, stroke(OUT, 6))
        cv.drawLine(-92, 172, -92, 1000, stroke(OUT, 6))
        cv.drawLine(92, 172, 92, 1000, stroke(OUT, 6))
        text(cv, "7", 0, 520, 190, "#FFFFFF", OUT, 0.12)
        # hood
        hood = skia.Path()
        hood.addOval(R(-150, 150, 150, 260))
        cv.drawPath(hood, fill("#2468D8"))
        cv.drawPath(hood, stroke(OUT, 6))
        cv.drawOval(R(-70, 160, 70, 230), fill(C["shade"]))
        for sx in (-1, 1):
            cv.drawLine(sx * 52, 240, sx * 56, 360, stroke("#FFFFFF", 9))
            oval(cv, sx * 56, 368, 9, 9, fill("#FFFFFF"))
    elif who == "lily":
        cv.drawPath(torso, fill("#FFD23F"))
        for xx in (-150, -100, 100, 150):
            cv.drawLine(xx, 300, xx, 1000, stroke("#F2B705", 5, 160))
        wv = skia.Path()
        wv.moveTo(-80, 172)
        wv.quadTo(0, 330, 80, 172)
        wv.close()
        cv.drawPath(wv, fill("#FFFFFF"))
        cv.drawLine(0, 300, 0, 1000, stroke(OUT, 6))
        for i in range(5):
            oval(cv, 0, 360 + i * 120, 14, 14, fill("#B8501F"))
            oval(cv, 0, 360 + i * 120, 14, 14, stroke(OUT, 4))
        cv.drawPath(wv, stroke(OUT, 6))
    else:  # sophia
        cv.drawPath(torso, fill("#2A2638"))
        top = skia.Path()
        top.moveTo(-84, 172)
        top.lineTo(84, 172)
        top.lineTo(0, 470)
        top.close()
        cv.drawPath(top, fill("#FF3D81"))
        for sx in (-1, 1):
            lap = skia.Path()
            lap.moveTo(sx * 70, 168)
            lap.lineTo(sx * 170, 205)
            lap.lineTo(sx * 60, 520)
            lap.lineTo(0, 470)
            lap.close()
            cv.drawPath(lap, fill("#3B3650"))
            cv.drawPath(lap, stroke(OUT, 6))
        cv.drawPath(top, stroke(OUT, 6))
        # silver necklace
        nk = skia.Path()
        nk.moveTo(-58, 176)
        nk.quadTo(0, 330, 58, 176)
        cv.drawPath(nk, stroke("#E9EEF9", 6))
        oval(cv, 0, 290, 15, 15, fill("#E9EEF9"))
        oval(cv, 0, 290, 15, 15, stroke(OUT, 4))
    cv.drawPath(torso, stroke(OUT, 7))
    if who == "lily":  # peter-pan collar
        for sx in (-1, 1):
            c = skia.Path()
            c.addOval(R(sx * 62 - 52, 170, sx * 62 + 52, 232))
            cv.drawPath(c, fill("#FFFFFF"))
            cv.drawPath(c, stroke(OUT, 5))


def head(cv, C, E):
    hp = skia.Path()
    hp.moveTo(0, -168)
    hp.cubicTo(100, -168, 152, -110, 152, -28)
    hp.cubicTo(152, 85, 92, 168, 0, 172)
    hp.cubicTo(-92, 168, -152, 85, -152, -28)
    hp.cubicTo(-152, -110, -100, -168, 0, -168)
    hp.close()
    cv.drawPath(hp, fill(C["skin"]))
    cv.drawPath(hp, stroke(OUT, 7))
    # soft shading near the chin
    sh = skia.Path()
    sh.moveTo(-100, 130)
    sh.quadTo(0, 190, 100, 130)
    sh.quadTo(0, 160, -100, 130)
    cv.drawPath(sh, fill(C["shade"], 150))


def face(cv, who, C, E, talk, t, look):
    # blush
    b = E.get("blush", 0.3)
    for sx in (-1, 1):
        oval(cv, sx * 92, 72, 30, 16, fill(C["blush"], int(150 * b)))
    # eyes
    bm = blink_mult(t, C["ph"])
    eo = E["eo"] * bm
    for sx in (-1, 1):
        ex, ey = sx * 62, 14
        if E.get("closed"):
            p = skia.Path()
            p.moveTo(ex - 36, ey + 8)
            p.quadTo(ex, ey - 36, ex + 36, ey + 8)
            cv.drawPath(p, stroke(OUT, 10))
            continue
        if eo < 0.16:
            p = skia.Path()
            p.moveTo(ex - 36, ey)
            p.quadTo(ex, ey + 14, ex + 36, ey)
            cv.drawPath(p, stroke(OUT, 9))
            continue
        rx, ry = 40, 50 * eo
        white = skia.Path()
        white.addOval(R(ex - rx, ey - ry, ex + rx, ey + ry))
        cv.drawPath(white, fill("#FFFFFF"))
        cv.save()
        cv.clipPath(white, doAntiAlias=True)
        ix, iy = ex + look * 13, ey + 5
        irx, iry = 31, min(40, ry * 0.9)
        oval(cv, ix, iy, irx, iry, fill(C["eye"]))
        oval(cv, ix, iy - iry * 0.35, irx * 0.9, iry * 0.55, fill("#000000", 55))
        oval(cv, ix, iy, 16 * E["pu"], 20 * E["pu"], fill("#1B1020"))
        oval(cv, ix - 11, iy - 13, 10, 10, fill("#FFFFFF"))
        oval(cv, ix + 11, iy + 11, 5, 5, fill("#FFFFFF", 230))
        if E.get("tear"):
            oval(cv, ix, iy + iry * 0.55, irx * 0.9, 9, fill("#BFE6FF", 190))
        li, lo = E["li"], E["lo"]
        inner_x, outer_x = ex - sx * rx, ex + sx * rx
        top = ey - ry
        if li or lo:
            poly = skia.Path()
            poly.moveTo(inner_x - 12, top - 40)
            poly.lineTo(outer_x + 12, top - 40)
            poly.lineTo(outer_x + 12, top + lo)
            poly.lineTo(inner_x - 12, top + li)
            poly.close()
            cv.drawPath(poly, fill(C["skin"]))
        cv.restore()
        cv.drawPath(white, stroke(OUT, 5))
        lid = skia.Path()
        if li or lo:
            lid.moveTo(inner_x, top + li)
            lid.quadTo(ex, top + (li + lo) / 2 - 6, outer_x, top + lo)
        else:
            lid.moveTo(ex - rx, ey)
            lid.cubicTo(ex - rx, ey - ry * 1.38, ex + rx, ey - ry * 1.38, ex + rx, ey)
        cv.drawPath(lid, stroke(OUT, 10))
        if C["girl"]:
            lash = skia.Path()
            lash.moveTo(outer_x, top + lo + 8)
            lash.lineTo(outer_x + sx * 17, top + lo - 8)
            cv.drawPath(lash, stroke(OUT, 7))
        if E.get("tear") and sx == 1:
            td = skia.Path()
            td.moveTo(ex + 22, ey + ry - 4)
            td.quadTo(ex + 34, ey + ry + 26, ex + 22, ey + ry + 40)
            td.quadTo(ex + 10, ey + ry + 26, ex + 22, ey + ry - 4)
            cv.drawPath(td, fill("#8FD3FF"))
            cv.drawPath(td, stroke(OUT, 3))
    # eyebrows
    bcol = C["hair"] if who != "sophia" else "#17142A"
    thick = 14 if not C["girl"] else 10
    for sx in (-1, 1):
        by = E["by"] + (E.get("asym", 0) if sx == 1 else 0)
        bt = E["bt"]
        p = skia.Path()
        p.moveTo(sx * 28, by - bt)
        p.quadTo(sx * 64, by - 16, sx * 100, by + bt * 0.25)
        cv.drawPath(p, stroke(bcol, thick))
    # nose
    npth = skia.Path()
    npth.moveTo(-6, 58)
    npth.quadTo(0, 70, 8, 62)
    cv.drawPath(npth, stroke(C["shade"], 6))
    mouth(cv, C, E, talk, t)
    if E.get("sweat"):
        sy = 20 + math.sin(t * 4) * 6
        d = skia.Path()
        d.moveTo(128, -100 + sy)
        d.quadTo(160, -48 + sy, 128, -34 + sy)
        d.quadTo(96, -48 + sy, 128, -100 + sy)
        cv.drawPath(d, fill("#9BDCFF"))
        cv.drawPath(d, stroke(OUT, 4))


def mouth(cv, C, E, talk, t):
    my = 104
    cv.save()
    cv.translate(0, my)
    kind = E["mouth"]
    if talk > 0.09:
        w = 26 + 20 * talk
        h = 7 + 40 * talk
        m = skia.Path()
        m.addOval(R(-w, -h * 0.35, w, h * 1.0))
        cv.drawPath(m, fill("#7B1E34"))
        cv.save()
        cv.clipPath(m, doAntiAlias=True)
        oval(cv, 0, h * 0.85, w * 0.7, h * 0.55, fill("#FF7A93"))
        cv.drawRect(R(-w, -h * 0.4, w, -h * 0.4 + min(14, h * 0.5)), fill("#FFFFFF"))
        cv.restore()
        cv.drawPath(m, stroke(OUT, 6))
    elif kind in ("smile",):
        p = skia.Path()
        p.moveTo(-34, 0)
        p.quadTo(0, 30, 34, 0)
        cv.drawPath(p, stroke(OUT, 8))
    elif kind == "grin":
        m = skia.Path()
        m.moveTo(-46, -4)
        m.quadTo(0, 66, 46, -4)
        m.close()
        cv.drawPath(m, fill("#7B1E34"))
        cv.save()
        cv.clipPath(m, doAntiAlias=True)
        cv.drawRect(R(-50, -8, 50, 12), fill("#FFFFFF"))
        oval(cv, 0, 38, 24, 12, fill("#FF7A93"))
        cv.restore()
        cv.drawPath(m, stroke(OUT, 6))
    elif kind == "smirk":
        p = skia.Path()
        p.moveTo(-30, 10)
        p.quadTo(10, 30, 42, -10)
        cv.drawPath(p, stroke(OUT, 8))
        cv.drawLine(46, -14, 52, -22, stroke(OUT, 5))
    elif kind == "frown":
        p = skia.Path()
        p.moveTo(-30, 24)
        p.quadTo(0, -10, 30, 24)
        cv.drawPath(p, stroke(OUT, 8))
    elif kind == "frownt":
        p = skia.Path()
        p.moveTo(-28, 16)
        p.quadTo(0, 2, 28, 16)
        cv.drawPath(p, stroke(OUT, 9))
    elif kind == "flat":
        p = skia.Path()
        p.moveTo(-24, 8)
        p.quadTo(0, 12, 26, 4)
        cv.drawPath(p, stroke(OUT, 8))
    elif kind == "wobble":
        p = skia.Path()
        p.moveTo(-34, 12)
        for i in range(4):
            x0 = -34 + i * 17
            p.quadTo(x0 + 8.5, 12 + (-10 if i % 2 == 0 else 10) + math.sin(t * 20) * 2, x0 + 17, 12)
        cv.drawPath(p, stroke(OUT, 7))
    elif kind == "o":
        oval(cv, 0, 10, 20, 28, fill("#7B1E34"))
        oval(cv, 0, 10, 20, 28, stroke(OUT, 6))
        oval(cv, 0, 24, 12, 9, fill("#FF7A93"))
    elif kind == "fake":
        p = skia.Path()
        p.moveTo(-42, 0)
        p.quadTo(0, 36, 42, 0)
        cv.drawPath(p, stroke(OUT, 8))
        cv.drawLine(-42, 0, -48, -6, stroke(OUT, 6))
        cv.drawLine(42, 0, 48, -6, stroke(OUT, 6))
    cv.restore()


def front_hair(cv, who, C, E, t):
    p = fill(C["hair"])
    o = stroke(OUT, 6)
    hi = C["hair_hi"]
    if who == "ethan":
        h = skia.Path()
        h.moveTo(-164, 12)
        h.cubicTo(-196, -150, -100, -232, 0, -224)
        h.cubicTo(100, -232, 196, -150, 164, 12)
        pts = [(150, -44), (122, -78), (106, -26), (66, -96), (44, -36), (4, -104),
               (-22, -40), (-62, -98), (-86, -34), (-122, -84), (-138, -28), (-164, 12)]
        for x, y in pts:
            h.lineTo(x, y)
        h.close()
        cv.drawPath(h, p)
        # messy spikes on top
        for (x0, y0, x1, y1, x2, y2) in [(-110, -190, -150, -258, -52, -214),
                                         (-30, -214, -4, -282, 44, -214),
                                         (40, -210, 100, -270, 120, -190),
                                         (100, -190, 168, -232, 156, -140)]:
            sp = skia.Path()
            sp.moveTo(x0, y0)
            sp.lineTo(x1, y1)
            sp.lineTo(x2, y2)
            sp.close()
            cv.drawPath(sp, p)
            cv.drawPath(sp, stroke(OUT, 5))
        cv.drawPath(h, o)
        g = skia.Path()
        g.moveTo(-90, -170)
        g.quadTo(-30, -205, 40, -190)
        cv.drawPath(g, stroke(hi, 14, 190))
    elif who == "lily":
        h = skia.Path()
        h.moveTo(-166, 6)
        h.cubicTo(-200, -160, -100, -236, 0, -228)
        h.cubicTo(100, -236, 200, -160, 166, 6)
        h.lineTo(150, -30)
        h.quadTo(100, -72, 30, -92)       # sweeping bangs
        h.quadTo(-50, -112, -80, -150)
        h.quadTo(-120, -90, -150, -30)
        h.lineTo(-166, 6)
        h.close()
        cv.drawPath(h, p)
        cv.drawPath(h, o)
        for sx in (-1, 1):
            lock = skia.Path()
            lock.moveTo(sx * 150, -40)
            lock.quadTo(sx * 190, 80, sx * 160, 190)
            lock.quadTo(sx * 128, 100, sx * 132, -30)
            lock.close()
            cv.drawPath(lock, p)
            cv.drawPath(lock, stroke(OUT, 5))
        g = skia.Path()
        g.moveTo(-100, -176)
        g.quadTo(-10, -226, 82, -184)
        cv.drawPath(g, stroke(hi, 15, 200))
        # scrunchie on the ponytail
        oval(cv, 100, -176, 32, 24, fill("#FF4D8D"))
        oval(cv, 100, -176, 32, 24, stroke(OUT, 5))
    else:  # sophia
        for sx in (-1, 1):
            c = skia.Path()
            c.moveTo(0, -232)
            c.cubicTo(sx * 112, -232, sx * 198, -150, sx * 172, 10)
            c.lineTo(sx * 190, 330)
            c.quadTo(sx * 146, 350, sx * 120, 300)
            c.cubicTo(sx * 150, 160, sx * 138, 20, sx * 112, -30)
            c.cubicTo(sx * 84, -86, sx * 40, -112, 0, -104)
            c.close()
            cv.drawPath(c, p)
            cv.drawPath(c, o)
            g = skia.Path()
            g.moveTo(sx * 40, -190)
            g.quadTo(sx * 120, -170, sx * 150, -70)
            cv.drawPath(g, stroke(hi, 13, 170))


def extras(cv, C, E, t):
    if E.get("hearts"):
        for i in range(3):
            ph = (t * 0.7 + i / 3.0) % 1.0
            heart(cv, -120 + i * 120 + math.sin(t * 3 + i) * 10, -230 - ph * 150, 0.5 + 0.2 * i % 1,
                  "#FF4D8D", int(255 * (1 - ph)))
    if E.get("sparkle"):
        for i in range(4):
            a = 120 + 80 * math.sin(t * 5 + i * 1.7)
            sparkle(cv, [-190, 190, -150, 170][i], [-120, -100, 80, 110][i], 0.8 + 0.3 * math.sin(t * 4 + i),
                    "#FFF3A0", int(clamp(a, 0, 255)))


# ----------------------------------------------------------------------------
# BACKGROUNDS (drawn once, cached)
# ----------------------------------------------------------------------------
BG_CACHE = {}


def make_surface():
    return skia.Surface(W, H)


def bg_hallway():
    s = make_surface()
    cv = s.getCanvas()
    cv.drawRect(R(0, 0, W, 1120), grad_paint(0, 1120, "#7FD3FF", "#E8F9FF"))
    for x in (160, 540, 920):
        rrect(cv, x - 130, -20, x + 130, 52, 20, fill("#FFFFFF"))
        oval(cv, x, 60, 190, 70, fill("#FFFFFF", 60))
    # window with sunshine
    rrect(cv, 60, 150, 330, 470, 24, fill("#FFF6B8"))
    for i in range(3):
        cv.drawLine(60 + i * 90, 150, 60 + i * 90, 470, stroke("#FFFFFF", 8))
    cv.drawLine(60, 310, 330, 310, stroke("#FFFFFF", 8))
    rrect(cv, 60, 150, 330, 470, 24, stroke(OUT, 6))
    # dance poster
    rrect(cv, 700, 120, 990, 500, 26, fill("#FF4D8D"))
    rrect(cv, 700, 120, 990, 500, 26, stroke(OUT, 7))
    text(cv, "SCHOOL", 845, 240, 78, "#FFFFFF", OUT, 0.15)
    text(cv, "DANCE", 845, 330, 100, "#FFE14D", OUT, 0.15)
    text(cv, "FRIDAY NIGHT", 845, 400, 40, "#FFFFFF", None)
    sparkle(cv, 760, 440, 1.0)
    sparkle(cv, 940, 180, 0.8)
    # lockers
    colors = ["#2F80FF", "#12C2A8", "#FFA41B", "#FF5C8A"]
    for i in range(9):
        x = i * 140 - 40
        c = colors[i % 4]
        cv.drawRect(R(x, 560, x + 138, 1110), fill(c))
        cv.drawRect(R(x, 560, x + 138, 1110), stroke(OUT, 6))
        for k in range(6):
            cv.drawLine(x + 30, 600 + k * 16, x + 108, 600 + k * 16, stroke(OUT, 5, 150))
        rrect(cv, x + 100, 800, x + 116, 880, 8, fill("#FFFFFF"))
        cv.drawRect(R(x + 20, 940, x + 118, 1040), stroke(OUT, 4, 130))
    cv.drawRect(R(0, 1100, W, 1130), fill("#FFFFFF", 200))
    # floor
    cv.drawRect(R(0, 1120, W, H), grad_paint(1120, H, "#FFD166", "#F6A04D"))
    for k in range(1, 9):
        y = 1120 + (k ** 1.7) * 14
        cv.drawLine(0, y, W, y, stroke("#FFFFFF", 4, 120))
    for x in range(-2400, 3500, 300):
        cv.drawLine(540, 1120, x, H, stroke("#FFFFFF", 4, 120))
    return s.makeImageSnapshot()


def bg_entrance():
    s = make_surface()
    cv = s.getCanvas()
    cv.drawRect(R(0, 0, W, H), grad_paint(0, H, "#FFE9A8", "#FFD1E0"))
    cv.drawRect(R(0, 0, W, H), radial_paint(540, 760, 950, [("#FFFFFF", 255, 0), ("#FFFFFF", 0, 1)]))
    for sx in (0, 1):
        l = 90 + sx * 460
        cv.drawRect(R(l, 250, l + 440, 1250), fill("#2A4FA8"))
        for r in range(3):
            for c in range(2):
                cv.drawRect(R(l + 30 + c * 200, 290 + r * 300, l + 200 + c * 200, 530 + r * 300),
                            fill("#FFFFFF", 230))
        cv.drawRect(R(l, 250, l + 440, 1250), stroke(OUT, 8))
    rrect(cv, 70, 200, W - 70, 260, 14, fill("#16316F"))
    text(cv, "WELCOME", 540, 245, 50, "#FFE14D", None)
    cv.drawRect(R(0, 1250, W, H), grad_paint(1250, H, "#F7C98B", "#E8A15F"))
    for k in range(1, 6):
        y = 1250 + (k ** 1.7) * 20
        cv.drawLine(0, y, W, y, stroke("#FFFFFF", 4, 110))
    for i in range(7):
        a = i * 0.22 - 0.66
        cv.drawLine(540, 760, 540 + math.sin(a) * 1500, 760 + math.cos(a) * 1500, stroke("#FFFFFF", 26, 50))
    return s.makeImageSnapshot()


def bg_bedroom():
    s = make_surface()
    cv = s.getCanvas()
    cv.drawRect(R(0, 0, W, H), grad_paint(0, H, "#1C1B5E", "#4B2A8A"))
    # window + moon + stars
    rrect(cv, 640, 180, 990, 640, 30, fill("#0F1450"))
    oval(cv, 850, 340, 70, 70, fill("#FFF4B0"))
    oval(cv, 880, 325, 62, 62, fill("#0F1450"))
    for (x, y) in [(700, 260), (760, 520), (930, 560), (690, 420), (940, 240)]:
        sparkle(cv, x, y, 0.45)
    rrect(cv, 640, 180, 990, 640, 30, stroke("#FFFFFF", 10, 230))
    cv.drawLine(815, 180, 815, 640, stroke("#FFFFFF", 8, 230))
    cv.drawLine(640, 410, 990, 410, stroke("#FFFFFF", 8, 230))
    # string lights
    p = skia.Path()
    p.moveTo(0, 60)
    p.quadTo(270, 190, 540, 80)
    p.quadTo(810, -20, W, 90)
    cv.drawPath(p, stroke("#1A1A40", 5))
    for i, c in enumerate(["#FFE14D", "#FF6BA8", "#6BE3FF", "#9BFF8A"] * 4):
        f = i / 15.0
        x = f * W
        y = 60 + math.sin(f * math.pi * 2) * 40 + (1 - abs(0.5 - f) * 2) * 40
        oval(cv, x, y + 22, 15, 20, fill(c))
        oval(cv, x, y + 22, 30, 36, fill(c, 50))
    # poster
    rrect(cv, 90, 260, 330, 600, 16, fill("#FF8A1F"))
    oval(cv, 210, 430, 80, 80, fill("#FFB066"))
    cv.drawArc(R(130, 350, 290, 510), 0, 360, False, stroke(OUT, 5))
    cv.drawLine(210, 350, 210, 510, stroke(OUT, 5))
    cv.drawLine(130, 430, 290, 430, stroke(OUT, 5))
    rrect(cv, 90, 260, 330, 600, 16, stroke(OUT, 6))
    # desk + lamp glow
    cv.drawRect(R(0, 1280, W, 1420), fill("#7A4B2A"))
    cv.drawRect(R(0, 1420, W, H), fill("#2C1B5E"))
    cv.drawRect(R(0, 760, W, 1280), fill("#6A3FB8", 0))
    cv.drawRect(R(0, 0, W, H), radial_paint(900, 1180, 900, [("#FFC56B", 120, 0), ("#FFC56B", 0, 1)]))
    return s.makeImageSnapshot()


def bg_vote():
    s = make_surface()
    cv = s.getCanvas()
    cv.drawRect(R(0, 0, W, H), grad_paint(0, H, "#5B2BE0", "#FF3D81"))
    cv.drawRect(R(0, 0, W, H), radial_paint(540, 500, 900, [("#FFFFFF", 70, 0), ("#FFFFFF", 0, 1)]))
    rnd = np.random.RandomState(7)
    for _ in range(40):
        sparkle(cv, rnd.randint(0, W), rnd.randint(0, H), rnd.uniform(0.3, 0.9), "#FFF3A0", int(rnd.randint(60, 200)))
    return s.makeImageSnapshot()


BG_MAKERS = {"hallway": bg_hallway, "entrance": bg_entrance, "bedroom": bg_bedroom, "vote": bg_vote}


def get_bg(name, blur):
    key = (name, blur)
    if key in BG_CACHE:
        return BG_CACHE[key]
    if (name, 0) not in BG_CACHE:
        BG_CACHE[(name, 0)] = BG_MAKERS[name]()
    img = BG_CACHE[(name, 0)]
    if blur:
        s = make_surface()
        pa = skia.Paint()
        pa.setImageFilter(skia.ImageFilters.Blur(blur, blur, skia.TileMode.kClamp))
        s.getCanvas().drawImage(img, 0, 0, skia.SamplingOptions(), pa)
        img = s.makeImageSnapshot()
    BG_CACHE[key] = img
    return img


# ----------------------------------------------------------------------------
# PROPS
# ----------------------------------------------------------------------------
def prop_tickets(cv, x, y, s, shake, t):
    cv.save()
    jx = math.sin(t * 40) * 5 if shake else 0
    jy = math.cos(t * 33) * 4 if shake else 0
    cv.translate(x + jx, y + jy)
    cv.scale(s, s)
    for (rot, c, dx, dy) in [(-14, "#FFD23F", -26, -10), (6, "#FF4D8D", 20, 6)]:
        cv.save()
        cv.translate(dx, dy)
        cv.rotate(rot)
        rrect(cv, -130, -80, 130, 80, 16, fill(c))
        rrect(cv, -130, -80, 130, 80, 16, stroke(OUT, 6))
        cv.drawLine(70, -80, 70, 80, stroke("#FFFFFF", 5, 200))
        text(cv, "DANCE", -22, 14, 58, "#FFFFFF", OUT, 0.14)
        sparkle(cv, 100, 0, 0.7, "#FFFFFF")
        cv.restore()
    # hand: fingers over the bottom, thumb on the left
    skin = CHARS["ethan"]["skin"]
    for i in range(4):
        rrect(cv, -90 + i * 42, 30, -90 + i * 42 + 38, 150, 18, fill(skin))
        rrect(cv, -90 + i * 42, 30, -90 + i * 42 + 38, 150, 18, stroke(OUT, 5))
    thumb = skia.Path()
    thumb.addOval(R(-128, 20, -70, 120))
    cv.drawPath(thumb, fill(skin))
    cv.drawPath(thumb, stroke(OUT, 5))
    cv.restore()


def cup(cv, x, y, s, rot):
    cv.save()
    cv.translate(x, y)
    cv.rotate(rot)
    cv.scale(s, s)
    body_ = skia.Path()
    body_.moveTo(-60, -90)
    body_.lineTo(60, -90)
    body_.lineTo(46, 100)
    body_.lineTo(-46, 100)
    body_.close()
    cv.drawPath(body_, fill("#FFF8EC"))
    sleeve = skia.Path()
    sleeve.moveTo(-54, -30)
    sleeve.lineTo(54, -30)
    sleeve.lineTo(49, 50)
    sleeve.lineTo(-49, 50)
    sleeve.close()
    cv.drawPath(sleeve, fill("#B5651D"))
    cv.drawPath(body_, stroke(OUT, 6))
    rrect(cv, -68, -118, 68, -86, 14, fill("#E63946"))
    rrect(cv, -68, -118, 68, -86, 14, stroke(OUT, 6))
    cv.restore()


def prop_cups(cv, x, y, s, t, spill_at):
    """Lily holding two coffees. After spill_at seconds they fall."""
    skin = CHARS["lily"]["skin"]
    if t < spill_at:
        shake = math.sin(t * 30) * 3 * clamp((t - 0.5) * 2)
        cup(cv, x - 150 + shake, y, s, -4)
        cup(cv, x + 150 - shake, y, s, 4)
        for sx in (-1, 1):
            xx = x + sx * 150
            for i in range(3):
                rrect(cv, xx - 48 + i * 34, y + 30 * s, xx - 48 + i * 34 + 30, y + 130 * s, 15, fill(skin))
                rrect(cv, xx - 48 + i * 34, y + 30 * s, xx - 48 + i * 34 + 30, y + 130 * s, 15, stroke(OUT, 5))
    else:
        d = t - spill_at
        fy = y + 600 * d * d * 2.2
        cup(cv, x - 150 - d * 90, min(fy, 1480), s, -30 - d * 120)
        cup(cv, x + 150 + d * 90, min(fy, 1480), s, 30 + d * 120)
        # coffee puddle
        pr = clamp(d * 2.5) * 230
        oval(cv, x, 1560, pr, pr * 0.22, fill("#7B4A21"))
        oval(cv, x, 1560, pr, pr * 0.22, stroke(OUT, 5))
        for i in range(8):
            a = i * 0.8
            sx_ = x + math.cos(a) * 150 * d * 3
            sy_ = 1480 - abs(math.sin(a * 2)) * 220 * d * (1 - d) * 3
            oval(cv, sx_, sy_, 10, 14, fill("#7B4A21", int(255 * clamp(1 - d))))


def prop_whisper(cv, label, x, y, t, delay):
    k = bounce((t - delay) * 4)
    if t < delay:
        return
    cv.save()
    cv.translate(x, y)
    cv.scale(k, k)
    tw = skia.Font(TF, 40).measureText(label)
    rrect(cv, -tw / 2 - 30, -46, tw / 2 + 30, 36, 30, fill("#FFFFFF", 235))
    rrect(cv, -tw / 2 - 30, -46, tw / 2 + 30, 36, 30, stroke(OUT, 5))
    text(cv, label, 0, 8, 40, "#2B1730", None)
    cv.restore()


def prop_pop(cv, label, x, y, size, color, t):
    k = bounce(t * 4.5)
    cv.save()
    cv.translate(x, y)
    cv.rotate(-6)
    cv.scale(k, k)
    text(cv, label, 0, 0, size, color, OUT, 0.2)
    cv.restore()


# --- phone UI (screen space) ---
def prop_phone(cv, ph, t):
    cx, top, pw, phh = 540, 560, 700, 960
    l = cx - pw / 2
    rrect(cv, l - 6, top - 6, l + pw + 6, top + phh + 6, 76, fill("#14142B"))
    rrect(cv, l + 12, top + 12, l + pw - 12, top + phh - 12, 62, fill("#F5F7FF"))
    rrect(cv, l + 12, top + 12, l + pw - 12, top + 120, 62, fill("#FFFFFF"))
    cv.drawRect(R(l + 12, top + 70, l + pw - 12, top + 120), fill("#FFFFFF"))
    rrect(cv, cx - 70, top + 26, cx + 70, top + 50, 12, fill("#14142B"))
    text(cv, "Messages", cx, top + 105, 40, "#2B1730", None)
    y = top + 160
    msgs = ph["msgs"]
    for i, (who, msg, t0) in enumerate(msgs):
        age = t - t0
        if age < 0:
            continue
        k = bounce(age * 5)
        C = CHARS[who]
        lines = wrap(msg, 42, 430)
        bh = 40 + len(lines) * 52
        cv.save()
        cv.translate(l + 40, y)
        cv.scale(1, k)
        oval(cv, 36, 36, 36, 36, fill(C["tag"]))
        oval(cv, 36, 36, 36, 36, stroke(OUT, 4))
        text(cv, C["name"][0], 36, 52, 40, "#FFFFFF", OUT, 0.15)
        bc = "#FFE9A0" if who == "lily" else "#FFC2DA"
        rrect(cv, 90, 0, 90 + 500, bh, 34, fill(bc))
        rrect(cv, 90, 0, 90 + 500, bh, 34, stroke(OUT, 4))
        for j, ln in enumerate(lines):
            text(cv, ln, 118, 50 + j * 52, 42, "#2B1730", None, align="left")
        cv.restore()
        y += bh + 26
    ty = ph.get("typing")
    if ty and ty[0] is not None:
        who, until = ty
        C = CHARS[who]
        cv.save()
        cv.translate(l + 40, y)
        oval(cv, 36, 36, 36, 36, fill(C["tag"]))
        oval(cv, 36, 36, 36, 36, stroke(OUT, 4))
        text(cv, C["name"][0], 36, 52, 40, "#FFFFFF", OUT, 0.15)
        rrect(cv, 90, 0, 250, 76, 38, fill("#E5E7F2"))
        rrect(cv, 90, 0, 250, 76, 38, stroke(OUT, 4))
        for i in range(3):
            yy = 38 - abs(math.sin(t * 7 - i * 0.7)) * 12
            oval(cv, 126 + i * 36, yy, 10, 10, fill("#7A7F9E"))
        cv.restore()


def prop_vote(cv, opts, t, vtime):
    text(cv, "WHAT SHOULD", 540, 640, 92, "#FFE14D", "#2B1730", 0.16)
    text(cv, "ETHAN DO?", 540, 740, 104, "#FFFFFF", "#2B1730", 0.16)
    cols = [("#FF5A5F", "A"), ("#2FA8FF", "B"), ("#22C55E", "C")]
    y = 800
    for i, (c, letter) in enumerate(cols):
        k = bounce((t - 0.35 - i * 0.3) * 4)
        if t < 0.35 + i * 0.3:
            y += 170
            continue
        cv.save()
        cv.translate(540, y + 70)
        cv.scale(k, k)
        rrect(cv, -460, -70, 460, 70, 40, fill(c))
        rrect(cv, -460, -70, 460, 70, 40, stroke(OUT, 7))
        oval(cv, -385, 0, 46, 46, fill("#FFFFFF"))
        oval(cv, -385, 0, 46, 46, stroke(OUT, 5))
        text(cv, letter, -385, 20, 58, c, None)
        lines = wrap(opts[letter], 44, 700)
        base = 14 - (len(lines) - 1) * 24
        for j, ln in enumerate(lines):
            text(cv, ln, -315, base + j * 50, 44, "#FFFFFF", OUT, 0.18, align="left")
        cv.restore()
        y += 170
    if t > 1.6:
        k = 1 + 0.04 * math.sin(t * 6)
        cv.save()
        cv.translate(540, 1385)
        cv.scale(k, k)
        text(cv, "TEAM LILY  vs  TEAM SOPHIA", 0, 0, 52, "#FFFFFF", OUT, 0.2)
        cv.restore()
    if t > 2.2:
        k = 1 + 0.05 * math.sin(t * 6)
        cv.save()
        cv.translate(540, 1480)
        cv.scale(k, k)
        text(cv, "COMMENT  A,  B  or  C", 0, 0, 62, "#FFE14D", OUT, 0.2)
        cv.restore()
    if vtime > 0:
        k = bounce(vtime * 4)
        cv.save()
        cv.translate(540, 1565)
        cv.scale(k, k)
        text(cv, "FOLLOW FOR PART 2", 0, 0, 56, "#FFFFFF", OUT, 0.2)
        cv.restore()


# ----------------------------------------------------------------------------
# AUDIO: voices, sound effects, music
# ----------------------------------------------------------------------------
VOICES = {
    # three clearly different voices. If a voice is missing the next one is tried.
    "ethan": dict(edge=["en-US-AndrewNeural", "en-US-BrianNeural", "en-US-GuyNeural"],
                  rate="+3%", pitch="-2Hz", esp="-v en-us+m3 -s 172 -p 36"),
    "lily": dict(edge=["en-US-AriaNeural", "en-US-JennyNeural"],
                 rate="+9%", pitch="+7Hz", esp="-v en-us+f3 -s 186 -p 78"),
    "sophia": dict(edge=["en-GB-SoniaNeural", "en-GB-LibbyNeural"],
                   rate="-7%", pitch="-6Hz", esp="-v en-gb+f2 -s 158 -p 28"),
}
EDGE_OK = True


def read_wav(path):
    with wave.open(path) as w:
        n, sr, ch = w.getnframes(), w.getframerate(), w.getnchannels()
        data = np.frombuffer(w.readframes(n), dtype=np.int16).astype(np.float32) / 32768.0
    if ch > 1:
        data = data.reshape(-1, ch).mean(1)
    if sr != SR:
        x = np.linspace(0, len(data) - 1, int(len(data) * SR / sr))
        data = np.interp(x, np.arange(len(data)), data).astype(np.float32)
    return data


async def _edge(txt, voice, rate, pitch, out):
    import edge_tts
    c = edge_tts.Communicate(txt, voice, rate=rate, pitch=pitch)
    await asyncio.wait_for(c.save(out), 30)


def synth(who, line):
    global EDGE_OK
    os.makedirs(WORK, exist_ok=True)
    V = VOICES[who]
    rate = line.get("rate", V["rate"])
    pitch = line.get("pitch", V["pitch"])
    key = hashlib.md5(f"{who}|{line['text']}|{rate}|{pitch}|{EDGE_OK}".encode()).hexdigest()[:12]
    wavp = os.path.join(WORK, f"voice_{key}.wav")
    if not os.path.exists(wavp):
        done = False
        if EDGE_OK:
            for v in V["edge"]:
                mp3 = os.path.join(WORK, f"voice_{key}.mp3")
                try:
                    asyncio.run(_edge(line["text"], v, rate, pitch, mp3))
                    subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-i", mp3, "-ar", str(SR), "-ac", "1", wavp],
                                   check=True)
                    done = True
                    print(f"  voice ok  {who:6s} {v}")
                    break
                except Exception as e:  # noqa
                    print(f"  voice {v} failed: {type(e).__name__}")
            if not done:
                EDGE_OK = False
                print("  edge-tts is not working, switching to the backup voices (espeak-ng).")
        if not done:
            cmd = ["espeak-ng"] + V["esp"].split() + ["-w", wavp, line["text"]]
            try:
                subprocess.run(cmd, check=True)
            except Exception as e:  # noqa
                print("  no voice engine available, using silence:", e)
                sig = np.zeros(int(1.6 * SR), dtype=np.float32)
                with wave.open(wavp, "wb") as w:
                    w.setnchannels(1)
                    w.setsampwidth(2)
                    w.setframerate(SR)
                    w.writeframes((sig * 32767).astype(np.int16).tobytes())
    d = read_wav(wavp)
    idx = np.where(np.abs(d) > 0.012)[0]
    if len(idx):
        d = d[max(0, idx[0] - int(0.04 * SR)): idx[-1] + int(0.08 * SR)]
    rms = float(np.sqrt(np.mean(d ** 2)) + 1e-6)
    d = np.clip(d * (0.13 / rms), -0.98, 0.98).astype(np.float32)
    return d


def env(sig, n_frames):
    """mouth-open amount (0..1) for each video frame"""
    hop = SR // FPS
    out = []
    for i in range(n_frames):
        seg = sig[i * hop:(i + 1) * hop]
        out.append(float(np.sqrt(np.mean(seg ** 2))) if len(seg) else 0.0)
    out = np.array(out)
    if len(out) and out.max() > 0:
        out = out / (np.percentile(out, 92) + 1e-6)
    out = np.clip(out, 0, 1)
    sm = np.convolve(out, np.ones(3) / 3, mode="same")
    return sm


def tt(n):
    return np.arange(int(n * SR)) / SR


def sfx_make(name):
    if name == "bass":
        t = tt(0.9)
        f = 120 * np.exp(-t * 3.5) + 34
        return np.sin(2 * np.pi * np.cumsum(f) / SR) * np.exp(-t * 3.2) * 1.0 + \
            np.random.RandomState(1).randn(len(t)) * np.exp(-t * 40) * 0.25
    if name == "whoosh":
        t = tt(0.5)
        n = np.random.RandomState(2).randn(len(t))
        n = np.convolve(n, np.ones(30) / 30, mode="same")
        return n * np.sin(np.pi * t / 0.5) ** 2 * 1.6
    if name == "buzz":
        t = tt(0.55)
        g = ((t % 0.28) < 0.14).astype(float)
        return np.sign(np.sin(2 * np.pi * 150 * t)) * 0.25 * g * np.exp(-t * 1.2)
    if name == "ding":
        t = tt(0.7)
        return (np.sin(2 * np.pi * 988 * t) + 0.5 * np.sin(2 * np.pi * 1480 * t)) * np.exp(-t * 7) * 0.4
    if name == "pop":
        t = tt(0.15)
        return np.sin(2 * np.pi * (500 + 1800 * t) * t) * np.exp(-t * 25) * 0.5
    if name == "heart":
        out = np.zeros(int(2.6 * SR))
        for k in range(3):
            for off, amp in ((0.0, 1.0), (0.22, 0.7)):
                s0 = int((k * 0.85 + off) * SR)
                t = tt(0.18)
                b = np.sin(2 * np.pi * 58 * t) * np.exp(-t * 20) * amp
                out[s0:s0 + len(b)] += b
        return out
    if name == "splash":
        t = tt(0.7)
        n = np.random.RandomState(3).randn(len(t))
        n = np.convolve(n, np.ones(8) / 8, mode="same")
        return n * np.exp(-t * 7) * 1.1 + np.sin(2 * np.pi * 140 * t) * np.exp(-t * 12) * 0.4
    if name == "sting":
        t = tt(1.1)
        sig = sum(np.sign(np.sin(2 * np.pi * f * t)) for f in (392.0, 415.3, 587.3))
        return sig * np.exp(-t * 3.5) * 0.12
    if name == "rise":
        t = tt(1.0)
        return np.sin(2 * np.pi * np.cumsum(200 + 900 * t ** 2) / SR) * t ** 2 * 0.25
    return np.zeros(100)


NOTE = {"C3": 130.81, "G2": 98.0, "A2": 110.0, "F2": 87.31, "E3": 164.81,
        "C": [261.63, 329.63, 392.0, 523.25], "G": [196.0, 246.94, 293.66, 392.0],
        "Am": [220.0, 261.63, 329.63, 440.0], "F": [174.61, 220.0, 261.63, 349.23],
        "Em": [164.81, 196.0, 246.94, 329.63]}


def pluck(freq, dur, vol, decay=9.0):
    t = tt(dur)
    w = (2 / np.pi) * np.arcsin(np.sin(2 * np.pi * freq * t))  # triangle
    return w * np.exp(-t * decay) * vol


def music_segment(mood, dur):
    n = int(dur * SR)
    out = np.zeros(n)
    if mood in ("silent", None):
        return out
    if mood == "bright":
        bar = 60 / 118 * 4
        prog = ["C", "G", "Am", "F"]
        pat = [0, 1, 2, 3, 2, 1, 2, 3]
        eighth = bar / 8
        i = 0
        while i * eighth < dur:
            ch = prog[int(i // 8) % 4]
            f = NOTE[ch][pat[i % 8]] * 2
            s0 = int(i * eighth * SR)
            p = pluck(f, 0.3, 0.09)
            out[s0:s0 + len(p)] += p[:max(0, n - s0)]
            if i % 8 == 0:
                b = pluck(NOTE[ch][0] / 2, 0.9, 0.16, 3)
                out[s0:s0 + len(b)] += b[:max(0, n - s0)]
            if i % 2 == 0:
                k = tt(0.15)
                kk = np.sin(2 * np.pi * (110 * np.exp(-k * 20) + 42) * k) * np.exp(-k * 18) * 0.14
                out[s0:s0 + len(kk)] += kk[:max(0, n - s0)]
            i += 1
    elif mood in ("tense", "tense_soft"):
        t = tt(dur)
        amp = 0.05 if mood == "tense_soft" else 0.08
        out += (np.sin(2 * np.pi * 110 * t) + 0.6 * np.sin(2 * np.pi * 164.8 * t) +
                0.4 * np.sin(2 * np.pi * 233.1 * t)) * amp * (0.7 + 0.3 * np.sin(2 * np.pi * 0.5 * t))
        j = 0
        while j * 1.0 < dur:
            s0 = int(j * SR)
            k = tt(0.2)
            kk = np.sin(2 * np.pi * 52 * k) * np.exp(-k * 14) * 0.2
            out[s0:s0 + len(kk)] += kk[:max(0, n - s0)]
            j += 1
    elif mood == "sad":
        prog = ["Am", "F", "C", "G"]
        i = 0
        step = 0.55
        while i * step < dur:
            ch = prog[int(i // 4) % 4]
            f = NOTE[ch][[0, 2, 1, 3][i % 4]] * 2
            s0 = int(i * step * SR)
            p = pluck(f, 0.9, 0.1, 4)
            out[s0:s0 + len(p)] += p[:max(0, n - s0)]
            i += 1
        t = tt(dur)
        out += np.sin(2 * np.pi * 110 * t) * 0.035
    fade = min(int(0.06 * SR), n // 2)
    if fade > 0:
        out[:fade] *= np.linspace(0, 1, fade)
        out[-fade:] *= np.linspace(1, 0, fade)
    return out


# ----------------------------------------------------------------------------
# EPISODE 1
# ----------------------------------------------------------------------------
def episode1():
    E, L, S = "ethan", "lily", "sophia"
    B = []

    def add(**k):
        B.append(k)

    # ---- HOOK -------------------------------------------------------------
    add(bg="hallway", blur=10, mood="tense_soft",
        chars={E: dict(x=.46, y=640, s=1.9, e="nervous", look=[(0, 0.0)])},
        props=[("tickets", dict(x=860, y=1130, s=1.45, shake=True))],
        say=dict(who=E, text="I was about to ask my best friend to the dance.", vo=True),
        zoom=(1.0, 1.1), sfx=[(0.0, "heart", 0.6)])
    add(bg="entrance", blur=0, mood="silent", cover=True, flash=0.5, shake=0.6,
        chars={E: dict(x=.26, y=840, s=1.15, e="shocked"), S: dict(x=.76, y=840, s=1.15, e="cold", look=[(0, -0.6)])},
        pops=[("?!", dict(x=300, y=330, size=150, color="#FFE14D", t0=0.1))],
        say=dict(who=E, text="Then my ex came back.", vo=True), zoom=(1.0, 1.14),
        sfx=[(0.0, "bass", 0.9), (0.0, "sting", 0.7)], tint=("#FF0050", 45), pad=0.1)

    # ---- HALLWAY: Ethan + Lily -----------------------------------------------
    add(bg="hallway", mood="bright", sfx=[(0.0, "whoosh", 0.5)], flash=0.3,
        chars={E: dict(x=.72, y=860, s=1.15, e="nervous", look=[(0, -0.8)]),
               L: dict(x=.30, y=860, s=1.15, e="curious", anim=dict(x=(0.05, 0.30), s=(1.0, 1.2)))},
        say=dict(who=L, text="Ethan! What's in your hand?"), zoom=(1.0, 1.06))
    add(bg="hallway", mood="bright",
        chars={E: dict(x=.72, y=860, s=1.3, e="nervous"), L: dict(x=.30, y=860, s=1.1, e="curious")},
        pops=[("!!", dict(x=800, y=420, size=120, color="#FFE14D", t0=0.0))],
        say=dict(who=E, text="Nothing!", rate="+12%"), zoom=(1.0, 1.05))
    add(bg="hallway", mood="bright",
        chars={E: dict(x=.72, y=860, s=1.1, e="nervous", look=[(0, -0.8)]),
               L: dict(x=.30, y=860, s=1.3, e="happy")},
        props=[("tickets", dict(x=540, y=1170, s=0.9, shake=False))],
        say=dict(who=L, text="Two dance tickets? Who's the lucky girl?", rate="+10%"), zoom=(1.0, 1.08),
        sfx=[(0.0, "pop", 0.5)])
    add(bg="hallway", mood="bright",
        chars={E: dict(x=.70, y=860, s=1.35, e="smirk"), L: dict(x=.28, y=860, s=1.05, e="curious", look=[(0, 0.8)])},
        say=dict(who=E, text="Maybe I'll tell you after practice."), zoom=(1.0, 1.06))
    add(bg="hallway", mood="bright",
        chars={E: dict(x=.74, y=860, s=1.05, e="smirk"),
               L: dict(x=.30, y=860, s=1.3, e=[(0, "laugh"), (1.5, "flustered")])},
        say=dict(who=L, text="A secret? I hate secrets! Wait here. I'm getting coffee.", rate="+8%"),
        zoom=(1.0, 1.07))
    add(bg="hallway", mood="bright", blur=6,
        chars={E: dict(x=.5, y=700, s=1.7, e="hopeful", look=[(0, 0.8)])},
        say=dict(who=E, text="She smiled. Today's the day.", vo=True), zoom=(1.0, 1.1))

    # ---- SOPHIA RETURNS ---------------------------------------------------
    add(bg="entrance", mood="silent", dur=2.2, tint=("#1E2A78", 70), sfx=[(0.0, "whoosh", 0.5), (0.2, "bass", 0.7)],
        chars={S: dict(x=.5, y=900, s=1.2, e="cold", anim=dict(s=(0.75, 1.25), y=(980, 880)))},
        whispers=[("Is that... Sophia?", 300, 520, 0.5), ("She's BACK?!", 790, 640, 1.1), ("No way...", 330, 780, 1.7)],
        zoom=(1.0, 1.08))
    add(bg="entrance", mood="silent", chars={E: dict(x=.5, y=700, s=1.7, e="shocked")},
        say=dict(who=E, text="...Sophia?"), sfx=[(0.0, "heart", 0.5)], zoom=(1.0, 1.1))
    add(bg="entrance", mood="silent", chars={S: dict(x=.5, y=700, s=1.7, e="soft", look=[(0, 0.7), (0.9, 0.0)])},
        say=dict(who=S, text="Hi, Ethan.", pitch="-8Hz", rate="-12%"), zoom=(1.0, 1.1))

    # ---- THE CONFESSION -----------------------------------------------------
    add(bg="hallway", mood="sad", blur=5, tint=("#1E2A78", 40),
        chars={E: dict(x=.27, y=880, s=1.2, e="hurt", look=[(0, 0.7)]),
               S: dict(x=.75, y=880, s=1.2, e="soft", look=[(0, -0.7)])},
        say=dict(who=E, text="You left. Six months. No call. Nothing."), zoom=(1.0, 1.06))
    add(bg="hallway", mood="sad", blur=8, tint=("#1E2A78", 40),
        chars={S: dict(x=.5, y=720, s=1.75, e=[(0, "sad"), (2.2, "soft")], look=[(0, 0.8), (1.6, 0.0)])},
        say=dict(who=S, text="I know you probably hate me, but I came back for you.", rate="-10%", pitch="-8Hz"),
        zoom=(1.0, 1.1), sfx=[(0.0, "heart", 0.35)])
    # Lily hears it
    add(bg="hallway", mood="silent", dur=3.2, tint=("#0A2A6E", 60), sfx=[(0.0, "heart", 0.7), (1.9, "splash", 0.9)],
        chars={L: dict(x=.60, y=760, s=1.5, e=[(0, "shocked"), (1.5, "hurt_smile")], look=[(0, -0.8)])},
        props=[("cups", dict(x=540, y=1180, s=1.1, spill=2.0))],
        zoom=(1.0, 1.12), corner=True)
    add(bg="hallway", mood="tense", blur=4,
        chars={E: dict(x=.28, y=880, s=1.2, e="worried", look=[(0, 0.6)]),
               S: dict(x=.74, y=880, s=1.2, e="cold", look=[(0, 1.0)])},
        say=dict(who=E, text="Why now?"), zoom=(1.0, 1.04))
    add(bg="hallway", mood="tense", blur=4,
        chars={E: dict(x=.28, y=880, s=1.1, e="worried", look=[(0, 0.6)]),
               S: dict(x=.72, y=880, s=1.3, e="cold", look=[(0, 1.0)])},
        say=dict(who=S, text="Not here.", rate="-10%", pitch="-8Hz"), zoom=(1.0, 1.04))

    # ---- NIGHT ----------------------------------------------------------
    add(bg="bedroom", mood="sad", dur=1.5, chars={E: dict(x=.5, y=720, s=1.55, e="worried", look=[(0, 0.6)])},
        props=[("tickets", dict(x=830, y=1160, s=0.85, shake=False))],
        pops=[("THAT NIGHT...", dict(x=540, y=1450, size=84, color="#FFFFFF", t0=0.0))],
        zoom=(1.0, 1.06))
    add(bg="bedroom", mood="sad", dur=1.1, sfx=[(0.0, "buzz", 0.8)],
        chars={E: dict(x=.5, y=330, s=0.95, e="curious")},
        phone=dict(msgs=[], typing=(L, 1.0)), zoom=(1.0, 1.0))
    add(bg="bedroom", mood="sad", sfx=[(0.0, "ding", 0.7)],
        chars={E: dict(x=.5, y=330, s=0.95, e="happy")},
        phone=dict(msgs=[(L, "Hey! Pizza tomorrow? You still haven't told me who the lucky girl is!", 0.0)]),
        say=dict(who=L, text="Hey! Pizza tomorrow? You still haven't told me who the lucky girl is!", rate="+8%"),
        sub=False, zoom=(1.0, 1.0))
    add(bg="bedroom", mood="tense", dur=1.2,
        chars={E: dict(x=.5, y=330, s=0.95, e="nervous")},
        phone=dict(msgs=[(L, "Hey! Pizza tomorrow? You still haven't told me who the lucky girl is!", -5)],
                   typing=(L, 0.55)), zoom=(1.0, 1.0))
    add(bg="bedroom", mood="tense", sfx=[(0.0, "buzz", 0.8), (0.55, "ding", 0.7)],
        chars={E: dict(x=.5, y=330, s=0.95, e="shocked")},
        phone=dict(msgs=[(L, "Hey! Pizza tomorrow? You still haven't told me who the lucky girl is!", -5),
                         (S, "Old basketball court. 9 PM tonight. Please come. I'll tell you everything.", 0.5)]),
        say=dict(who=S, text="Old basketball court. Nine tonight. Please come. I'll tell you everything.",
                 rate="-8%", pitch="-8Hz"),
        pre=0.6, sub=False, zoom=(1.0, 1.0))
    add(bg="bedroom", mood="tense", dur=1.3, sfx=[(0.0, "heart", 0.8)],
        chars={E: dict(x=.5, y=330, s=0.95, e="worried", look=[(0, -0.7), (0.5, 0.7)])},
        phone=dict(msgs=[(L, "Hey! Pizza tomorrow? You still haven't told me who the lucky girl is!", -5),
                         (S, "Old basketball court. 9 PM tonight. Please come. I'll tell you everything.", -5)]),
        zoom=(1.0, 1.0))

    # ---- VOTE ------------------------------------------------------------
    add(bg="vote", mood="tense_soft", vote=True,
        chars={E: dict(x=.5, y=330, s=0.95, e="worried")},
        say=dict(who=E, text="Comment A, B or C. I really don't know what to do.", vo=True),
        sub=False, pad=1.9, sfx=[(0.0, "rise", 0.35)], zoom=(1.0, 1.0))

    return dict(
        title="She Came Back at the Worst Time - Episode 1",
        file="episode_01",
        options={"A": "Go meet Sophia tonight.",
                 "B": "Ignore Sophia and reply to Lily like nothing happened.",
                 "C": "Call Lily now and tell her Sophia is back."},
        beats=B)


EPISODES = {1: episode1}


# ----------------------------------------------------------------------------
# PLAN + FRAME DRAWING
# ----------------------------------------------------------------------------
def pick_timed(v, lt):
    """value or [(t0, value), ...] -> value at local time lt"""
    if isinstance(v, list):
        cur = v[0][1]
        for t0, val in v:
            if lt >= t0:
                cur = val
        return cur
    return v


def build_plan(ep):
    beats = ep["beats"]
    t = 0.0
    for i, b in enumerate(beats):
        say = b.get("say")
        pre = b.get("pre", 0.12)
        post = b.get("pad", 0.3)
        if say:
            print(f"[{i+1:02d}/{len(beats)}] {say['who']}: {say['text']}")
            b["wav"] = synth(say["who"], say)
            vd = len(b["wav"]) / SR
            b["dur"] = max(b.get("dur", 0), pre + vd + post)
            b["env"] = env(b["wav"], int(vd * FPS) + 3)
        else:
            b["dur"] = b.get("dur", 1.5)
        b["pre"] = pre
        b["start"] = t
        t += b["dur"]
    return beats, t


def mix_audio(beats, total):
    n = int((total + 0.3) * SR)
    voice = np.zeros(n)
    fx = np.zeros(n)
    mus = np.zeros(n)
    for b in beats:
        s0 = int(b["start"] * SR)
        if "wav" in b:
            v0 = s0 + int(b["pre"] * SR)
            voice[v0:v0 + len(b["wav"])] += b["wav"]
        for off, name, gain in b.get("sfx", []):
            a = sfx_make(name) * gain
            p = s0 + int(off * SR)
            fx[p:p + len(a)] += a[:max(0, n - p)]
        m = music_segment(b.get("mood", "silent"), b["dur"])
        mus[s0:s0 + len(m)] += m[:max(0, n - s0)]
    mus *= 0.8
    # duck music under voices
    duck = np.convolve(np.abs(voice), np.ones(int(0.25 * SR)) / int(0.25 * SR), mode="same")
    mus *= 1 - 0.45 * np.clip(duck * 9, 0, 1)
    mix = voice * 1.0 + fx * 0.75 + mus
    peak = np.abs(mix).max() + 1e-6
    mix = mix / peak * 0.92
    return mix.astype(np.float32)


def write_wav(path, sig):
    stereo = np.stack([sig, sig], 1)
    with wave.open(path, "wb") as w:
        w.setnchannels(2)
        w.setsampwidth(2)
        w.setframerate(SR)
        w.writeframes((stereo * 32767).astype(np.int16).tobytes())


def draw_subtitle(cv, b, lt):
    say = b.get("say")
    if not say or b.get("sub") is False or lt < b["pre"]:
        return
    who = say["who"]
    C = CHARS[who]
    label = C["name"] + (" (thinking)" if say.get("vo") else "")
    k = bounce((lt - b["pre"]) * 7)
    lines = wrap(say["text"], 74, 900)
    y0 = 1330
    cv.save()
    cv.translate(540, y0)
    cv.scale(0.9 + 0.1 * k, 0.9 + 0.1 * k)
    tw = skia.Font(TF, 40).measureText(label)
    rrect(cv, -tw / 2 - 28, -56, tw / 2 + 28, 6, 30, fill(C["tag"]))
    rrect(cv, -tw / 2 - 28, -56, tw / 2 + 28, 6, 30, stroke(OUT, 5))
    text(cv, label, 0, -8, 40, "#FFFFFF", OUT, 0.14)
    for i, ln in enumerate(lines):
        text(cv, ln, 0, 78 + i * 88, 74, "#FFFFFF", OUT, 0.2)
    cv.restore()


def draw_frame(cv, b, t):
    lt = t - b["start"]
    frac = clamp(lt / b["dur"])
    # ---- camera (zoom + shake) ----
    z0, z1 = b.get("zoom", (1, 1))
    z = lerp(z0, z1, ease(frac))
    sh = b.get("shake", 0) * max(0, 1 - lt * 3)
    ox = math.sin(lt * 70) * 14 * sh
    oy = math.cos(lt * 63) * 14 * sh
    cv.save()
    cv.translate(W / 2 + ox, H * 0.42 + oy)
    cv.scale(z, z)
    cv.translate(-W / 2, -H * 0.42)
    cv.drawImage(get_bg(b["bg"], b.get("blur", 0)), 0, 0)
    # characters
    talk_who = b["say"]["who"] if b.get("say") and not b["say"].get("vo") else None
    order = sorted(b.get("chars", {}).items(), key=lambda kv: kv[1].get("y", 0))
    for who, c in order:
        x, y, s = c["x"] * W, c["y"], c["s"]
        an = c.get("anim", {})
        if "x" in an:
            x = lerp(an["x"][0], an["x"][1], ease(frac)) * W
        if "y" in an:
            y = lerp(an["y"][0], an["y"][1], ease(frac))
        if "s" in an:
            s = lerp(an["s"][0], an["s"][1], ease(frac))
        expr = pick_timed(c.get("e", "neutral"), lt)
        look = pick_timed(c.get("look", 0.0), lt) if isinstance(c.get("look"), list) else c.get("look", 0.0)
        talk = 0.0
        if who == talk_who and "env" in b:
            fi = int((lt - b["pre"]) * FPS)
            if 0 <= fi < len(b["env"]):
                talk = float(b["env"][fi])
        # warm glow behind characters in key shots
        if b["bg"] == "entrance" and who == "sophia":
            cv.drawRect(R(0, 0, W, H), radial_paint(x, y, 650 * s, [("#FFFFFF", 120, 0), ("#FFFFFF", 0, 1)]))
        draw_char(cv, who, x, y, s, expr, talk, t, look)
    # foreground corner wall (Lily peeking)
    if b.get("corner"):
        cv.drawRect(R(-40, 0, 300, H), fill("#2F80FF"))
        cv.drawRect(R(-40, 0, 300, H), stroke(OUT, 8))
        for k in range(8):
            cv.drawLine(40, 260 + k * 18, 230, 260 + k * 18, stroke(OUT, 6, 140))
    for name, kw in b.get("props", []):
        if name == "tickets":
            prop_tickets(cv, kw["x"], kw["y"], kw["s"], kw.get("shake"), lt)
        elif name == "cups":
            prop_cups(cv, kw["x"], kw["y"], kw["s"], lt, kw.get("spill", 99))
    cv.restore()

    # ---- screen-space overlays ----
    if b.get("tint"):
        cv.drawRect(R(0, 0, W, H), fill(b["tint"][0], b["tint"][1]))
    for label, x, y, d in [(w[0], w[1], w[2], w[3]) for w in b.get("whispers", [])]:
        prop_whisper(cv, label, x, y, lt, d)
    for label, kw in b.get("pops", []):
        if lt >= kw["t0"]:
            prop_pop(cv, label, kw["x"], kw["y"], kw["size"], kw["color"], lt - kw["t0"])
    if b.get("phone"):
        ph = dict(b["phone"])
        ph["msgs"] = [(w, m, t0 if t0 < 0 else t0) for (w, m, t0) in ph["msgs"]]
        ty = ph.get("typing")
        if ty:
            ph["typing"] = (ty[0], ty[1]) if lt < ty[1] * b["dur"] / b["dur"] else (None, 0)
        prop_phone(cv, ph, lt)
    if b.get("vote"):
        vt = lt - 0.0
        vtime = lt - (b["pre"] + len(b["wav"]) / SR - 0.4) if "wav" in b else 0
        prop_vote(cv, VOTE_OPTS, vt, max(0, vtime))
    # vignette
    cv.drawRect(R(0, 0, W, H), radial_paint(W / 2, H / 2, H * 0.78,
                                            [("#000000", 0, 0), ("#000000", 0, 0.55), ("#000000", 120, 1)]))
    draw_subtitle(cv, b, lt)
    if b.get("flash"):
        a = clamp(1 - lt * 6) * 255 * b["flash"] * 1.6
        if a > 0:
            cv.drawRect(R(0, 0, W, H), fill("#FFFFFF", int(min(255, a))))


VOTE_OPTS = {}


def beat_index(starts, t):
    return max(0, min(len(starts) - 1, bisect.bisect_right(starts, t) - 1))


def srt_time(t):
    ms = int(t * 1000)
    return f"{ms // 3600000:02d}:{ms // 60000 % 60:02d}:{ms // 1000 % 60:02d},{ms % 1000:03d}"


def main():
    global RS, WORK, OUTDIR, VOTE_OPTS
    ap = argparse.ArgumentParser()
    ap.add_argument("--episode", type=int, default=1)
    ap.add_argument("--preview", action="store_true", help="small and fast test render")
    ap.add_argument("--stills", action="store_true", help="only save one PNG per scene")
    args = ap.parse_args()
    if args.episode not in EPISODES:
        sys.exit(f"Episode {args.episode} is not in EPISODES. Add it at the bottom of render_episode.py.")
    if args.preview:
        RS = 0.5
    os.makedirs(WORK, exist_ok=True)
    os.makedirs(OUTDIR, exist_ok=True)
    load_font()
    ep = EPISODES[args.episode]()
    VOTE_OPTS = ep["options"]
    print("Writing the voices...")
    beats, total = build_plan(ep)
    print(f"Episode length: {total:.1f} seconds")
    if total > 60:
        print("WARNING: longer than 60 seconds. Shorten some lines or pauses.")
    elif total < 45:
        print("WARNING: shorter than 45 seconds.")
    starts = [b["start"] for b in beats]
    w_, h_ = int(W * RS), int(H * RS)
    surf = skia.Surface(w_, h_)
    cv = surf.getCanvas()

    def render(t):
        cv.save()
        cv.scale(RS, RS)
        cv.clear(col("#FFFFFF"))
        draw_frame(cv, beats[beat_index(starts, t)], t)
        cv.restore()
        return surf.makeImageSnapshot()

    if args.stills:
        for i, b in enumerate(beats):
            t = b["start"] + b["dur"] * 0.62
            img = render(t)
            img.save(os.path.join(OUTDIR, f"still_{i+1:02d}.png"), skia.kPNG)
        print("Saved stills to", OUTDIR)
        return

    print("Mixing the sound...")
    audio = mix_audio(beats, total)
    apath = os.path.join(WORK, "audio.wav")
    write_wav(apath, audio)

    nframes = int(total * FPS)
    mp4 = os.path.join(OUTDIR, ep["file"] + ".mp4")
    cmd = ["ffmpeg", "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "bgra", "-s", f"{w_}x{h_}",
           "-r", str(FPS), "-i", "-", "-i", apath, "-map", "0:v", "-map", "1:a",
           "-c:v", "libx264", "-preset", "medium", "-crf", "18", "-pix_fmt", "yuv420p",
           "-movflags", "+faststart", "-c:a", "aac", "-b:a", "192k", "-t", f"{total:.3f}", mp4]
    ff = subprocess.Popen(cmd, stdin=subprocess.PIPE)
    cover_t = next((b["start"] + b["dur"] * 0.6 for b in beats if b.get("cover")), 1.0)
    print(f"Drawing {nframes} frames...")
    for fi in range(nframes):
        t = fi / FPS
        img = render(t)
        arr = img.toarray(colorType=skia.kBGRA_8888_ColorType, alphaType=skia.kUnpremul_AlphaType)
        ff.stdin.write(np.ascontiguousarray(arr).tobytes())
        if fi % 150 == 0:
            print(f"  {fi}/{nframes}")
    ff.stdin.close()
    ff.wait()
    render(cover_t).save(os.path.join(OUTDIR, ep["file"] + "_cover.png"), skia.kPNG)

    # subtitle file (handy for editing)
    with open(os.path.join(OUTDIR, ep["file"] + ".srt"), "w", encoding="utf-8") as f:
        n = 1
        for b in beats:
            if b.get("say") and b.get("sub") is not False:
                a = b["start"] + b["pre"]
                f.write(f"{n}\n{srt_time(a)} --> {srt_time(b['start'] + b['dur'])}\n"
                        f"{CHARS[b['say']['who']]['name']}: {b['say']['text']}\n\n")
                n += 1
    print("DONE ->", mp4)


if __name__ == "__main__":
    main()
