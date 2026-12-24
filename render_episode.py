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
def mixhex(a, b, k):
    a, b = a.lstrip("#"), b.lstrip("#")
    return "#" + "".join("%02X" % int(int(a[i:i + 2], 16) * (1 - k) + int(b[i:i + 2], 16) * k) for i in (0, 2, 4))


CHARS = {
    "ethan": dict(skin="#F2AA78", shade="#DB8D58", hair="#2A1710", hair_hi="#7A5143",
                  eye="#7B4318", blush="#FF7A6B", ph=0.0, name="ETHAN", tag="#2F80FF", girl=False),
    "lily": dict(skin="#FFD3B0", shade="#F2B08A", hair="#C98443", hair_hi="#F6CF93",
                 eye="#17A673", blush="#FF7C9C", ph=1.7, name="LILY", tag="#FFC400", girl=True),
    "max": dict(skin="#C98F63", shade="#B07448", hair="#7A3E1D", hair_hi="#D08A52",
                eye="#3B7DD8", blush="#FF8A6B", ph=4.4, name="MAX", tag="#1FA36B", girl=False),
    "sophia": dict(skin="#F4C6A3", shade="#DFA37E", hair="#17142A", hair_hi="#6F7BE8",
                   eye="#7A4DFF", blush="#FF7C9C", ph=3.1, name="SOPHIA", tag="#FF3D81", girl=True),
}

# li/lo = how far the eyelid covers the eye at the inner / outer end (px)
# bt = brow tilt (+ = inner end raised = sad/worried, - = angry)
EXPR = {
    "neutral": dict(eo=1.0, li=0, lo=0, by=-70, bt=0, pu=1.0, mouth="smile", blush=0.3),
    "happy": dict(eo=0.92, li=0, lo=0, by=-78, bt=-2, pu=1.05, mouth="grin", blush=0.7),
    "excited": dict(eo=1.15, li=0, lo=0, by=-94, bt=-3, pu=1.2, mouth="grin", blush=0.9, sparkle=True),
    "hopeful": dict(eo=1.0, li=0, lo=0, by=-82, bt=8, pu=1.15, mouth="grin", blush=0.7, sparkle=True),
    "smirk": dict(eo=0.95, li=8, lo=5, by=-70, bt=-3, pu=1.0, mouth="smirk", blush=0.4, asym=-14),
    "teasing": dict(eo=0.95, li=6, lo=2, by=-72, bt=-4, pu=1.0, mouth="tongue", blush=0.6, asym=-16),
    "nervous": dict(eo=1.0, li=0, lo=0, by=-82, bt=16, pu=0.7, mouth="wobble", blush=0.8, sweat=True),
    "shocked": dict(eo=1.2, li=0, lo=0, by=-100, bt=4, pu=0.5, mouth="o", blush=0.2, fx="shock"),
    "sad": dict(eo=0.9, li=0, lo=16, by=-72, bt=22, pu=1.15, mouth="frown", blush=0.2, tear=True, fx="gloom"),
    "hurt_smile": dict(eo=0.95, li=0, lo=14, by=-74, bt=20, pu=1.15, mouth="fake", blush=0.2, tear=True),
    "cold": dict(eo=0.82, li=14, lo=12, by=-66, bt=-4, pu=1.0, mouth="flat", blush=0.1),
    "soft": dict(eo=0.92, li=4, lo=10, by=-72, bt=12, pu=1.1, mouth="smile", blush=0.3),
    "angry": dict(eo=0.95, li=20, lo=0, by=-62, bt=-20, pu=0.9, mouth="frownt", blush=0.1, fx="vein"),
    "hurt": dict(eo=1.0, li=0, lo=10, by=-76, bt=20, pu=1.0, mouth="frownt", blush=0.1, tear=True, fx="gloom"),
    "worried": dict(eo=1.05, li=0, lo=8, by=-84, bt=18, pu=0.8, mouth="wobble", blush=0.4, sweat=True),
    "flustered": dict(eo=0.9, li=0, lo=0, by=-78, bt=8, pu=1.15, mouth="smile", blush=1.0, hearts=True),
    "curious": dict(eo=1.1, li=0, lo=0, by=-90, bt=-4, pu=1.1, mouth="smile", blush=0.4, asym=-14, fx="question"),
    "heartbroken": dict(eo=0.95, li=0, lo=14, by=-76, bt=22, pu=1.2, mouth="quiver", blush=0.5, tear=True, fx="gloom"),
    "cry": dict(eo=0.85, li=0, lo=18, by=-72, bt=26, pu=1.25, mouth="quiver", blush=0.8, tear=True, cry=True,
                fx="gloom"),
    "forced_smile": dict(eo=0.95, li=0, lo=10, by=-76, bt=14, pu=1.1, mouth="fake", blush=0.2),
    "laugh": dict(eo=1.0, li=0, lo=0, by=-80, bt=-2, pu=1.0, mouth="grin", blush=0.8, closed=True),
}
NUM_KEYS = ("eo", "li", "lo", "by", "bt", "pu", "blush", "asym")
OTHER_KEYS = ("mouth", "sweat", "tear", "hearts", "sparkle", "closed", "fx", "cry")


def blend_expr(a, b, k):
    A, B = EXPR[a], EXPR[b]
    out = {n: lerp(A.get(n, 0), B.get(n, 0), k) for n in NUM_KEYS}
    src = B if k >= 0.5 else A
    for n in OTHER_KEYS:
        out[n] = src.get(n)
    return out


def blink_mult(t, ph):
    p = (t + ph * 1.37) % 3.3
    if p < 0.16:
        return abs(p - 0.08) / 0.08 * 0.9 + 0.1
    p2 = (t * 0.7 + ph * 2.1) % 7.1          # an extra quick blink now and then
    if p2 < 0.13:
        return abs(p2 - 0.065) / 0.065 * 0.9 + 0.1
    return 1.0


def hair_wave(t, ph, amp=1.0):
    return math.sin(t * 2.0 + ph) * 8 * amp


HEAD_PIVOT = 172


def head_path():
    hp = skia.Path()
    hp.moveTo(0, -168)
    hp.cubicTo(100, -168, 152, -110, 152, -28)
    hp.cubicTo(152, 85, 92, 168, 0, 172)
    hp.cubicTo(-92, 168, -152, 85, -152, -28)
    hp.cubicTo(-152, -110, -100, -168, 0, -168)
    hp.close()
    return hp


def draw_char(cv, who, x, y, s, E, talk, t, look=0.0, tilt=0.0, nod=0.0, boost=0.0, moving=False):
    C = CHARS[who]
    ph = C["ph"]
    cv.save()
    bob = math.sin(t * 2.2 + ph) * 5 * s
    if moving:
        bob -= abs(math.sin(t * 8.5 + ph)) * 16 * s
    cv.translate(x, y + bob)
    cv.scale(s, s)
    head_rot = tilt + math.sin(t * 1.3 + ph) * 1.3 + math.sin(t * 4.7 + ph) * 2.2 * talk
    if moving:
        head_rot += math.sin(t * 8.5 + ph) * 1.5
    body_rot = math.sin(t * 1.1 + ph) * 0.8 + (math.sin(t * 8.5 + ph) * 1.2 if moving else 0)
    breath = 1 + 0.012 * math.sin(t * 2.4 + ph)

    def head_tf():
        cv.translate(0, HEAD_PIVOT + nod)
        cv.rotate(head_rot)
        cv.translate(0, -HEAD_PIVOT)

    cv.save()
    head_tf()
    back_hair(cv, who, C, t, head_rot)
    cv.restore()

    cv.save()
    cv.translate(0, 170)
    cv.rotate(body_rot)
    cv.scale(1, breath)
    cv.translate(0, -170)
    body(cv, who, C)
    cv.restore()

    cv.save()
    head_tf()
    ears(cv, C)
    head(cv, C)
    face(cv, who, C, E, talk, t, look, boost)
    front_hair(cv, who, C, E, t)
    extras(cv, C, E, t)
    cv.restore()
    cv.restore()


def back_hair(cv, who, C, t, rot):
    p = fill(C["hair"])
    o = stroke(OUT, 6)
    if who == "ethan":
        path = skia.Path()
        path.addOval(R(-168, -212, 168, 60))
        cv.drawPath(path, p)
    elif who == "max":
        path = skia.Path()
        path.addOval(R(-160, -205, 160, 40))
        cv.drawPath(path, p)
    elif who == "lily":
        sw = hair_wave(t, C["ph"], 1.5) - rot * 5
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
        bk = skia.Path()
        bk.addRoundRect(R(-180, -200, 180, 230), 120, 120)
        cv.drawPath(bk, p)
        cv.drawPath(bk, o)
    else:
        sw = hair_wave(t, C["ph"], 0.7) - rot * 3
        bk = skia.Path()
        bk.moveTo(-190, -30)
        bk.cubicTo(-215, -230, 215, -230, 190, -30)
        bk.lineTo(215 + sw, 430)
        bk.quadTo(0, 470, -215 + sw, 430)
        bk.close()
        cv.drawPath(bk, p)
        cv.drawPath(bk, o)


def ears(cv, C):
    for sx in (-1, 1):
        oval(cv, sx * 148, 22, 28, 38, fill(C["skin"]))
        oval(cv, sx * 148, 22, 28, 38, stroke(OUT, 6))
        oval(cv, sx * 150, 24, 12, 18, fill(C["shade"]))


def body(cv, who, C):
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
        hood = skia.Path()
        hood.addOval(R(-150, 150, 150, 260))
        cv.drawPath(hood, fill("#2468D8"))
        cv.drawPath(hood, stroke(OUT, 6))
        cv.drawOval(R(-70, 160, 70, 230), fill(C["shade"]))
        for sx in (-1, 1):
            cv.drawLine(sx * 52, 240, sx * 56, 360, stroke("#FFFFFF", 9))
            oval(cv, sx * 56, 368, 9, 9, fill("#FFFFFF"))
    elif who == "max":
        cv.drawPath(torso, fill("#FFFFFF"))
        apron = skia.Path()
        apron.moveTo(-135, 330)
        apron.lineTo(135, 330)
        apron.lineTo(160, 1000)
        apron.lineTo(-160, 1000)
        apron.close()
        cv.drawPath(apron, fill("#1FA36B"))
        for sx in (-1, 1):
            cv.drawLine(sx * 62, 186, sx * 112, 335, stroke("#1FA36B", 26))
            cv.drawLine(sx * 62, 186, sx * 112, 335, stroke(OUT, 5, 0))
        cv.drawPath(apron, stroke(OUT, 6))
        rrect(cv, 20, 420, 120, 470, 10, fill("#FFFFFF"))
        rrect(cv, 20, 420, 120, 470, 10, stroke(OUT, 4))
        text(cv, "MAX", 70, 458, 34, "#2B1730", None)
        oval(cv, -70, 520, 34, 34, fill("#E63946"))
        oval(cv, -70, 520, 34, 34, stroke(OUT, 4))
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
    else:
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
        nk = skia.Path()
        nk.moveTo(-58, 176)
        nk.quadTo(0, 330, 58, 176)
        cv.drawPath(nk, stroke("#E9EEF9", 6))
        oval(cv, 0, 290, 15, 15, fill("#E9EEF9"))
        oval(cv, 0, 290, 15, 15, stroke(OUT, 4))
    cv.drawPath(torso, stroke(OUT, 7))
    if who == "lily":
        for sx in (-1, 1):
            c = skia.Path()
            c.addOval(R(sx * 62 - 52, 170, sx * 62 + 52, 232))
            cv.drawPath(c, fill("#FFFFFF"))
            cv.drawPath(c, stroke(OUT, 5))


def head(cv, C):
    hp = head_path()
    cv.drawPath(hp, fill(C["skin"]))
    sh = skia.Path()
    sh.moveTo(-104, 124)
    sh.quadTo(0, 196, 104, 124)
    sh.quadTo(0, 158, -104, 124)
    cv.drawPath(sh, fill(C["shade"], 150))
    cv.drawPath(hp, stroke(OUT, 7))


def face(cv, who, C, E, talk, t, look, boost):
    b = E.get("blush", 0.3)
    for sx in (-1, 1):
        oval(cv, sx * 92, 74, 31, 17, fill(C["blush"], int(150 * b)))
        if b > 0.65:
            for k in range(3):
                cv.drawLine(sx * (74 + k * 14), 70, sx * (68 + k * 14), 86, stroke("#FF4D6D", 4, int(180 * b)))
    # eyes
    bm = blink_mult(t, C["ph"])
    eo = E["eo"] * bm
    jit = 0.1 * math.sin(t * 1.9 + C["ph"]) + 0.07 * math.sin(t * 4.3 + C["ph"] * 2)
    lk = clamp(look + jit, -1.2, 1.2)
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
        ix, iy = ex + lk * 13, ey + 5
        irx, iry = 31, min(40, ry * 0.9)
        ip = skia.Paint(AntiAlias=True)
        ip.setShader(skia.GradientShader.MakeRadial(
            skia.Point(ix, iy + 6), irx * 1.15,
            [col(mixhex(C["eye"], "#FFFFFF", 0.35)), col(C["eye"]), col(mixhex(C["eye"], "#000000", 0.45))],
            [0.0, 0.6, 1.0]))
        oval(cv, ix, iy, irx, iry, ip)
        oval(cv, ix, iy - iry * 0.4, irx * 0.92, iry * 0.5, fill("#000000", 60))
        oval(cv, ix, iy, 16 * E["pu"], 20 * E["pu"], fill("#1B1020"))
        oval(cv, ix - 11, iy - 13, 10, 10, fill("#FFFFFF"))
        oval(cv, ix + 11, iy + 11, 5, 5, fill("#FFFFFF", 230))
        if E.get("tear"):
            oval(cv, ix, iy + iry * 0.55, irx * 0.9, 9, fill("#BFE6FF", 190))
        li, lo = E["li"], E["lo"]
        inner_x, outer_x = ex - sx * rx, ex + sx * rx
        top = ey - ry
        if li > 0.5 or lo > 0.5:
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
        if li > 0.5 or lo > 0.5:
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
        if E.get("cry"):
            for kk in range(2):
                ph_ = (t * 0.9 + kk * 0.5 + (0.2 if sx == 1 else 0)) % 1.0
                ty_ = ey + ry - 6 + ph_ * 120
                a_ = int(255 * (1 - ph_ * 0.8))
                cv.drawLine(ex + sx * 6, ey + ry - 4, ex + sx * 10, ty_ - 8, stroke("#8FD3FF", 9, 150))
                td2 = skia.Path()
                td2.moveTo(ex + sx * 10, ty_ - 18)
                td2.quadTo(ex + sx * 24, ty_ + 8, ex + sx * 10, ty_ + 16)
                td2.quadTo(ex + sx * -4, ty_ + 8, ex + sx * 10, ty_ - 18)
                cv.drawPath(td2, fill("#8FD3FF", a_))
                cv.drawPath(td2, stroke(OUT, 3, a_))
        if E.get("tear") and sx == 1 and not E.get("cry"):
            td = skia.Path()
            td.moveTo(ex + 22, ey + ry - 4)
            td.quadTo(ex + 34, ey + ry + 26, ex + 22, ey + ry + 40)
            td.quadTo(ex + 10, ey + ry + 26, ex + 22, ey + ry - 4)
            cv.drawPath(td, fill("#8FD3FF"))
            cv.drawPath(td, stroke(OUT, 3))
    # eyebrows: they lift when the voice gets stronger
    bcol = C["hair"]
    thick = 14 if not C["girl"] else 10
    for sx in (-1, 1):
        by = E["by"] + (E.get("asym", 0) if sx == 1 else 0) - boost * 16
        bt = E["bt"]
        p = skia.Path()
        p.moveTo(sx * 28, by - bt)
        p.quadTo(sx * 64, by - 16, sx * 100, by + bt * 0.25)
        cv.drawPath(p, stroke(bcol, thick))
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
    lip = "#C2457A" if C["girl"] else OUT
    cv.save()
    cv.translate(0, 104)
    kind = E["mouth"]
    if talk > 0.09:
        sh = 0.5 + 0.5 * math.sin(t * 11 + C["ph"] * 3)
        w = lerp(22, 36, sh) * (0.7 + 0.6 * talk)
        h = lerp(34, 9, sh) * talk + 6
        m = skia.Path()
        m.addOval(R(-w, -h * 0.35, w, h * 1.0))
        cv.drawPath(m, fill("#7B1E34"))
        cv.save()
        cv.clipPath(m, doAntiAlias=True)
        oval(cv, 0, h * 0.85, w * 0.7, h * 0.55, fill("#FF7A93"))
        cv.drawRect(R(-w, -h * 0.4, w, -h * 0.4 + min(14, h * 0.5)), fill("#FFFFFF"))
        cv.restore()
        cv.drawPath(m, stroke(OUT, 6))
    elif kind == "smile":
        p = skia.Path()
        p.moveTo(-34, 0)
        p.quadTo(0, 30, 34, 0)
        cv.drawPath(p, stroke(lip, 8))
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
    elif kind == "tongue":
        p = skia.Path()
        p.moveTo(-36, 0)
        p.quadTo(0, 34, 40, -2)
        cv.drawPath(p, stroke(lip, 8))
        oval(cv, 18, 24, 14, 17, fill("#FF7A93"))
        oval(cv, 18, 24, 14, 17, stroke(OUT, 4))
        cv.drawLine(18, 18, 18, 30, stroke(OUT, 3))
    elif kind == "smirk":
        p = skia.Path()
        p.moveTo(-30, 10)
        p.quadTo(10, 30, 42, -10)
        cv.drawPath(p, stroke(lip, 8))
        cv.drawLine(46, -14, 52, -22, stroke(OUT, 5))
    elif kind == "frown":
        p = skia.Path()
        p.moveTo(-30, 24)
        p.quadTo(0, -10, 30, 24)
        cv.drawPath(p, stroke(lip, 8))
    elif kind == "frownt":
        p = skia.Path()
        p.moveTo(-28, 16)
        p.quadTo(0, 2, 28, 16)
        cv.drawPath(p, stroke(lip, 9))
    elif kind == "flat":
        p = skia.Path()
        p.moveTo(-24, 8)
        p.quadTo(0, 12, 26, 4)
        cv.drawPath(p, stroke(lip, 8))
    elif kind == "wobble":
        p = skia.Path()
        p.moveTo(-34, 12)
        for i in range(4):
            x0 = -34 + i * 17
            p.quadTo(x0 + 8.5, 12 + (-10 if i % 2 == 0 else 10) + math.sin(t * 20) * 2, x0 + 17, 12)
        cv.drawPath(p, stroke(lip, 7))
    elif kind == "o":
        oval(cv, 0, 10, 20, 28, fill("#7B1E34"))
        oval(cv, 0, 10, 20, 28, stroke(OUT, 6))
        oval(cv, 0, 24, 12, 9, fill("#FF7A93"))
    elif kind == "quiver":
        j = math.sin(t * 34) * 2.5
        p = skia.Path()
        p.moveTo(-32, 26 + j)
        p.quadTo(-12, 4 - j, 0, 6)
        p.quadTo(12, 4 + j, 32, 26 - j)
        cv.drawPath(p, stroke(lip, 8))
    elif kind == "fake":
        p = skia.Path()
        p.moveTo(-42, 0)
        p.quadTo(0, 36 + math.sin(t * 14) * 2, 42, 0)
        cv.drawPath(p, stroke(lip, 8))
        cv.drawLine(-42, 0, -48, -6, stroke(OUT, 6))
        cv.drawLine(42, 0, 48, -6, stroke(OUT, 6))
    cv.restore()


def front_hair(cv, who, C, E, t):
    p = fill(C["hair"])
    o = stroke(OUT, 6)
    hi = C["hair_hi"]
    shadow = fill(C["shade"], 120)
    cl = head_path()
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
        cv.save()
        cv.clipPath(cl, doAntiAlias=True)
        cv.translate(0, 16)
        cv.drawPath(h, shadow)
        cv.restore()
        cv.drawPath(h, p)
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
        for sx in (-0.6, 0.2, 0.7):
            cv.drawLine(sx * 100, -120, sx * 100 + 6, -80, stroke(hi, 5, 150))
    elif who == "max":
        for (x0, y0, r0) in [(-132, -168, 44), (-72, -206, 46), (-8, -222, 48), (54, -212, 46),
                             (112, -184, 44), (148, -128, 38), (-160, -110, 36)]:
            oval(cv, x0, y0, r0, r0 * 0.9, fill(C["hair"]))
            oval(cv, x0, y0, r0, r0 * 0.9, stroke(OUT, 5))
        cap = skia.Path()
        cap.moveTo(-166, 10)
        cap.cubicTo(-200, -150, -110, -230, 0, -224)
        cap.cubicTo(110, -230, 200, -150, 166, 10)
        cap.lineTo(146, -44)
        xs = [146, 98, 50, 2, -46, -94, -146]
        edge = skia.Path()
        edge.moveTo(146, -44)
        for a, b in zip(xs[:-1], xs[1:]):
            cap.quadTo((a + b) / 2, -10, b, -56)
            edge.quadTo((a + b) / 2, -10, b, -56)
        cap.lineTo(-166, 10)
        cap.close()
        cv.save()
        cv.clipPath(cl, doAntiAlias=True)
        cv.translate(0, 14)
        cv.drawPath(cap, shadow)
        cv.restore()
        cv.drawPath(cap, p)
        cv.drawPath(edge, o)
        for (x0, y0) in [(-92, -190), (-18, -206), (56, -194), (116, -160)]:
            g = skia.Path()
            g.moveTo(x0 - 22, y0 + 8)
            g.quadTo(x0, y0 - 14, x0 + 22, y0 + 6)
            cv.drawPath(g, stroke(hi, 8, 190))
    elif who == "lily":
        h = skia.Path()
        h.moveTo(-166, 6)
        h.cubicTo(-200, -160, -100, -236, 0, -228)
        h.cubicTo(100, -236, 200, -160, 166, 6)
        h.lineTo(150, -30)
        h.quadTo(100, -72, 30, -92)
        h.quadTo(-50, -112, -80, -150)
        h.quadTo(-120, -90, -150, -30)
        h.lineTo(-166, 6)
        h.close()
        cv.save()
        cv.clipPath(cl, doAntiAlias=True)
        cv.translate(0, 16)
        cv.drawPath(h, shadow)
        cv.restore()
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
        oval(cv, 100, -176, 32, 24, fill("#FF4D8D"))
        oval(cv, 100, -176, 32, 24, stroke(OUT, 5))
    else:
        for sx in (-1, 1):
            c = skia.Path()
            c.moveTo(0, -232)
            c.cubicTo(sx * 112, -232, sx * 198, -150, sx * 172, 10)
            c.lineTo(sx * 190, 330)
            c.quadTo(sx * 146, 350, sx * 120, 300)
            c.cubicTo(sx * 150, 160, sx * 138, 20, sx * 112, -30)
            c.cubicTo(sx * 84, -86, sx * 40, -112, 0, -104)
            c.close()
            cv.save()
            cv.clipPath(cl, doAntiAlias=True)
            cv.translate(0, 14)
            cv.drawPath(c, shadow)
            cv.restore()
            cv.drawPath(c, p)
            cv.drawPath(c, o)
            g = skia.Path()
            g.moveTo(sx * 40, -190)
            g.quadTo(sx * 120, -170, sx * 150, -70)
            cv.drawPath(g, stroke(hi, 13, 170))


def extras(cv, C, E, t):
    fx = E.get("fx")
    if fx == "gloom":
        for k, x in enumerate((-60, -10, 40)):
            cv.drawLine(x, -140 + k * 4, x + 3, -78 + k * 8, stroke("#4A5BC4", 7, 170))
    elif fx == "shock":
        for sx in (-1, 1):
            for k in range(3):
                a = -0.9 + k * 0.45
                cv.drawLine(sx * (200 + math.cos(a) * 20), -90 + math.sin(a) * 130,
                            sx * (240 + math.cos(a) * 30), -100 + math.sin(a) * 160, stroke(OUT, 6))
    elif fx == "vein":
        cx_, cy_ = -112, -112
        for dx, dy, a0, a1 in ((-14, -14, 0, 90), (14, -14, 90, 180), (-14, 14, 270, 360), (14, 14, 180, 270)):
            cv.drawArc(R(cx_ + dx - 14, cy_ + dy - 14, cx_ + dx + 14, cy_ + dy + 14), a0, a1 - a0, False,
                       stroke("#E63946", 7))
    elif fx == "question":
        k = 1 + 0.08 * math.sin(t * 6)
        cv.save()
        cv.translate(170, -190)
        cv.rotate(12)
        cv.scale(k, k)
        text(cv, "?", 0, 0, 100, "#FFE14D", OUT, 0.2)
        cv.restore()
    if E.get("hearts"):
        for i in range(3):
            ph = (t * 0.7 + i / 3.0) % 1.0
            heart(cv, -120 + i * 120 + math.sin(t * 3 + i) * 10, -230 - ph * 150, 0.5 + (0.2 * i) % 1,
                  "#FF4D8D", int(255 * (1 - ph)))
    if E.get("sparkle"):
        for i in range(4):
            a = 120 + 80 * math.sin(t * 5 + i * 1.7)
            sparkle(cv, [-190, 190, -150, 170][i], [-120, -100, 80, 110][i], 0.8 + 0.3 * math.sin(t * 4 + i),
                    "#FFF3A0", int(clamp(a, 0, 255)))

# ----------------------------------------------------------------------------
# BACKGROUNDS (drawn once, cached, a bit sharper than the video so zooms stay clean)
# ----------------------------------------------------------------------------
BGS = 1.5
BG_CACHE = {}
LIN = None


def make_surface():
    s = skia.Surface(int(W * BGS), int(H * BGS))
    s.getCanvas().scale(BGS, BGS)
    return s


def bg_hallway():
    s = make_surface()
    cv = s.getCanvas()
    cv.drawRect(R(0, 0, W, 1120), grad_paint(0, 1120, "#7FD3FF", "#E8F9FF"))
    for x in (160, 540, 920):
        rrect(cv, x - 130, -20, x + 130, 52, 20, fill("#FFFFFF"))
        oval(cv, x, 60, 190, 70, fill("#FFFFFF", 60))
    rrect(cv, 60, 150, 330, 470, 24, fill("#FFF6B8"))
    for i in range(3):
        cv.drawLine(60 + i * 90, 150, 60 + i * 90, 470, stroke("#FFFFFF", 8))
    cv.drawLine(60, 310, 330, 310, stroke("#FFFFFF", 8))
    rrect(cv, 60, 150, 330, 470, 24, stroke(OUT, 6))
    rrect(cv, 700, 120, 990, 500, 26, fill("#FF4D8D"))
    rrect(cv, 700, 120, 990, 500, 26, stroke(OUT, 7))
    text(cv, "SCHOOL", 845, 240, 78, "#FFFFFF", OUT, 0.15)
    text(cv, "DANCE", 845, 330, 100, "#FFE14D", OUT, 0.15)
    text(cv, "FRIDAY NIGHT", 845, 400, 40, "#FFFFFF", None)
    sparkle(cv, 760, 440, 1.0)
    sparkle(cv, 940, 180, 0.8)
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
    cv.drawRect(R(0, 1120, W, H), grad_paint(1120, H, "#FFD166", "#F6A04D"))
    for k in range(1, 9):
        y = 1120 + (k ** 1.7) * 14
        cv.drawLine(0, y, W, y, stroke("#FFFFFF", 4, 120))
    for x in range(-2400, 3500, 300):
        cv.drawLine(540, 1120, x, H, stroke("#FFFFFF", 4, 120))
    return s.makeImageSnapshot()


def bg_bedroom():
    s = make_surface()
    cv = s.getCanvas()
    cv.drawRect(R(0, 0, W, H), grad_paint(0, H, "#1C1B5E", "#4B2A8A"))
    rrect(cv, 640, 180, 990, 640, 30, fill("#0F1450"))
    oval(cv, 850, 340, 70, 70, fill("#FFF4B0"))
    oval(cv, 880, 325, 62, 62, fill("#0F1450"))
    for (x, y) in [(700, 260), (760, 520), (930, 560), (690, 420), (940, 240)]:
        sparkle(cv, x, y, 0.45)
    rrect(cv, 640, 180, 990, 640, 30, stroke("#FFFFFF", 10, 230))
    cv.drawLine(815, 180, 815, 640, stroke("#FFFFFF", 8, 230))
    cv.drawLine(640, 410, 990, 410, stroke("#FFFFFF", 8, 230))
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
    rrect(cv, 90, 260, 330, 600, 16, fill("#FF8A1F"))
    oval(cv, 210, 430, 80, 80, fill("#FFB066"))
    cv.drawLine(210, 350, 210, 510, stroke(OUT, 5))
    cv.drawLine(130, 430, 290, 430, stroke(OUT, 5))
    oval(cv, 210, 430, 80, 80, stroke(OUT, 5))
    rrect(cv, 90, 260, 330, 600, 16, stroke(OUT, 6))
    cv.drawRect(R(0, 1280, W, 1420), fill("#7A4B2A"))
    cv.drawRect(R(0, 1420, W, H), fill("#2C1B5E"))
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


def bg_court():
    s = make_surface()
    cv = s.getCanvas()
    cv.drawRect(R(0, 0, W, 1020), grad_paint(0, 1020, "#0E1440", "#34307A"))
    oval(cv, 200, 250, 90, 90, fill("#FFF4B0"))
    oval(cv, 200, 250, 150, 150, fill("#FFF4B0", 40))
    rnd = np.random.RandomState(3)
    for _ in range(26):
        sparkle(cv, rnd.randint(0, W), rnd.randint(0, 700), rnd.uniform(0.25, 0.55), "#FFFFFF", int(rnd.randint(90, 220)))
    for i in range(14):
        x = i * 85 - 10
        h = 120 + (i * 53) % 170
        cv.drawRect(R(x, 940 - h, x + 80, 1020), fill("#171B52"))
        for r_ in range(int(h // 46)):
            if (i + r_) % 2 == 0:
                cv.drawRect(R(x + 16, 960 - h + r_ * 46, x + 34, 982 - h + r_ * 46), fill("#FFD866", 220))
    # hoop
    cv.drawLine(900, 1010, 900, 640, stroke("#2A2A4A", 18))
    rrect(cv, 740, 380, 1030, 640, 14, fill("#F4F6FF"))
    rrect(cv, 740, 380, 1030, 640, 14, stroke(OUT, 7))
    cv.drawRect(R(820, 470, 950, 570), stroke("#E63946", 8))
    oval(cv, 880, 650, 70, 16, stroke("#FF8A1F", 11))
    for k in range(-3, 4):
        cv.drawLine(880 + k * 20, 652, 880 + k * 9, 740, stroke("#FFFFFF", 4, 220))
    # street lamp
    cv.drawLine(120, 1010, 120, 420, stroke("#2A2A4A", 14))
    cv.drawLine(120, 420, 220, 420, stroke("#2A2A4A", 14))
    oval(cv, 230, 436, 44, 22, fill("#FFF2B0"))
    cv.drawRect(R(0, 0, W, H), radial_paint(230, 440, 700, [("#FFE9A0", 120, 0), ("#FFE9A0", 0, 1)]))
    # court
    cv.drawRect(R(0, 1020, W, H), grad_paint(1020, H, "#D2692F", "#8F3F18"))
    for k in range(1, 8):
        y = 1020 + (k ** 1.75) * 16
        cv.drawLine(0, y, W, y, stroke("#7A3410", 4, 90))
    oval(cv, 540, 1560, 430, 120, stroke("#FFFFFF", 9, 220))
    cv.drawLine(540, 1440, 540, H, stroke("#FFFFFF", 9, 220))
    cv.drawLine(0, 1020, W, 1020, stroke("#FFFFFF", 6, 180))
    return s.makeImageSnapshot()


def bg_pizza():
    s = make_surface()
    cv = s.getCanvas()
    cv.drawRect(R(0, 0, W, 860), grad_paint(0, 860, "#FFB36B", "#FF7F50"))
    for i in range(14):
        cv.drawRect(R(i * 80, 0, i * 80 + 80, 70), fill("#E63946" if i % 2 == 0 else "#FFFFFF"))
    cv.drawLine(0, 70, W, 70, stroke(OUT, 5))
    for x in (200, 540, 880):
        cv.drawLine(x, 70, x, 190, stroke(OUT, 5))
        sh = skia.Path()
        sh.moveTo(x - 40, 190)
        sh.lineTo(x + 40, 190)
        sh.lineTo(x + 85, 262)
        sh.lineTo(x - 85, 262)
        sh.close()
        cv.drawPath(sh, fill("#FFD23F"))
        cv.drawPath(sh, stroke(OUT, 6))
        cv.drawRect(R(0, 0, W, H), radial_paint(x, 290, 300, [("#FFF3B0", 150, 0), ("#FFF3B0", 0, 1)]))
    rrect(cv, 700, 330, 1010, 700, 16, fill("#1F4D3A"))
    rrect(cv, 700, 330, 1010, 700, 16, stroke("#8B5A2B", 16))
    text(cv, "MENU", 855, 420, 60, "#FFFFFF", None)
    for i, (a, b) in enumerate([("PIZZA", "5"), ("PASTA", "6"), ("SODA", "2")]):
        text(cv, a, 740, 500 + i * 70, 46, "#FFE9A0", None, align="left")
        text(cv, "$" + b, 975, 500 + i * 70, 46, "#FFE9A0", None, align="right")
    rrect(cv, 60, 340, 380, 700, 18, fill("#8FD3FF"))
    cv.drawLine(220, 340, 220, 700, stroke("#FFFFFF", 8))
    rrect(cv, 60, 340, 380, 700, 18, stroke(OUT, 7))
    text(cv, "OPEN", 220, 560, 90, "#FF4D8D", "#FFFFFF", 0.1)
    cv.drawRect(R(0, 760, W, 880), fill("#8B5A2B"))
    cv.drawRect(R(0, 760, W, 790), fill("#B07A45"))
    cv.drawRect(R(0, 880, W, H), grad_paint(880, H, "#7A4B2A", "#4E2C14"))
    for k in range(1, 12):
        cv.drawLine(0, 880 + k * 90, W, 880 + k * 90, stroke("#3E220E", 4, 120))
    return s.makeImageSnapshot()


BG_MAKERS = {"hallway": bg_hallway, "bedroom": bg_bedroom, "vote": bg_vote, "court": bg_court, "pizza": bg_pizza}


def get_bg(name, blur):
    global LIN
    if LIN is None:
        LIN = skia.SamplingOptions(skia.FilterMode.kLinear)
    key = (name, blur)
    if key in BG_CACHE:
        return BG_CACHE[key]
    if (name, 0) not in BG_CACHE:
        BG_CACHE[(name, 0)] = BG_MAKERS[name]()
    img = BG_CACHE[(name, 0)]
    if blur:
        s = skia.Surface(int(W * BGS), int(H * BGS))
        pa = skia.Paint()
        pa.setImageFilter(skia.ImageFilters.Blur(blur * BGS, blur * BGS, skia.TileMode.kClamp))
        s.getCanvas().drawImage(img, 0, 0, LIN, pa)
        img = s.makeImageSnapshot()
    BG_CACHE[key] = img
    return img


# ----------------------------------------------------------------------------
# PROPS
# ----------------------------------------------------------------------------
def prop_tickets(cv, x, y, s, shake, t, skin="#F2AA78"):
    cv.save()
    jx = math.sin(t * 40) * 4 if shake else 0
    jy = math.cos(t * 33) * 3 if shake else 0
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


_RND = np.random.RandomState(11)
DROPS = [(_RND.uniform(-520, 520), _RND.uniform(-950, -380), _RND.uniform(7, 16), _RND.uniform(0, 40))
         for _ in range(22)]
FLOOR_Y = 1500


def hand_open(cv, x, y, s, skin, t):
    cv.save()
    cv.translate(x + math.sin(t * 25) * 2, y)
    cv.scale(s, s)
    for k in range(4):
        cv.save()
        cv.rotate(-24 + k * 16)
        rrect(cv, -13, -100, 13, 0, 13, fill(skin))
        rrect(cv, -13, -100, 13, 0, 13, stroke(OUT, 5))
        cv.restore()
    oval(cv, 0, 6, 46, 40, fill(skin))
    oval(cv, 0, 6, 46, 40, stroke(OUT, 5))
    cv.restore()


def prop_cups(cv, x, y, s, lt, spill):
    """Lily holds two coffees. At `spill` they fall, hit the floor and the coffee splashes."""
    skin = CHARS["lily"]["skin"]
    if lt < spill:
        sh = math.sin(lt * 32) * 3 * clamp((lt - 0.5) * 1.5)
        for sx in (-1, 1):
            xx = x + sx * 150 + sh * sx
            cup(cv, xx, y, s, sx * 4)
            for i in range(3):
                rrect(cv, xx - 48 + i * 34, y + 30 * s, xx - 48 + i * 34 + 30, y + 130 * s, 15, fill(skin))
                rrect(cv, xx - 48 + i * 34, y + 30 * s, xx - 48 + i * 34 + 30, y + 130 * s, 15, stroke(OUT, 5))
        return
    d = lt - spill
    tf = 0.40                      # fall time
    lying_y = FLOOR_Y - 62 * s
    # puddle on the floor (flat ellipse in perspective)
    if d > tf:
        pu = ease((d - tf) / 1.2)
        rx, ry = 30 + 340 * pu, 10 + 60 * pu
        oval(cv, x, FLOOR_Y + 6, rx, ry, fill("#5E3414"))
        oval(cv, x, FLOOR_Y + 4, rx * 0.92, ry * 0.88, fill("#7B4A21"))
        oval(cv, x - rx * 0.25, FLOOR_Y - ry * 0.15, rx * 0.35, ry * 0.25, fill("#B07A45", 160))
        oval(cv, x, FLOOR_Y + 6, rx, ry, stroke(OUT, 4, 170))
    # falling / lying cups
    for sx, rest in ((-1, -88), (1, 94)):
        x0 = x + sx * 150
        if d < tf:
            u = (d / tf) ** 2
            cx_ = x0 + sx * 70 * (d / tf)
            cy_ = lerp(y, lying_y, u)
            ang = sx * 24 * (d / tf)
            cup(cv, cx_, cy_, s, ang)
        else:
            e = d - tf
            u2 = ease(e / 0.28)
            hop = abs(math.sin(e * 13)) * 36 * math.exp(-e * 7)
            cx_ = x0 + sx * (70 + 30 * u2)
            cup(cv, cx_, lying_y - hop, s, lerp(sx * 24, rest, u2))
            # coffee pours out of the lying cup into the puddle
            if e < 1.0:
                w = 20 * (1 - e)
                mx = cx_ + sx * 100 * s
                p = skia.Path()
                p.moveTo(mx, lying_y + 10)
                p.quadTo(mx + sx * 20, FLOOR_Y - 20, mx + sx * 12, FLOOR_Y + 6)
                cv.drawPath(p, stroke("#7B4A21", max(2, w)))
    # splash drops fly out and land on the floor
    if d > tf:
        e = d - tf
        for i, (vx, vy, rad, depth) in enumerate(DROPS):
            g = 2700.0
            fy = lying_y + 20 + vy * e + 0.5 * g * e * e
            fx = x + vx * e * 0.8
            land_y = FLOOR_Y + depth
            if fy < land_y:
                oval(cv, fx, fy, rad, rad * 1.25, fill("#7B4A21"))
                oval(cv, fx, fy, rad, rad * 1.25, stroke(OUT, 3, 170))
            else:
                el = oval
                el(cv, fx, land_y + 6, rad * 1.3, rad * 0.45, fill("#6A3D18", 230))
    # open hands after the drop
    for sx in (-1, 1):
        hand_open(cv, x + sx * 150, y + 60 * s, 0.9, skin, lt)


def prop_table(cv, pizza):
    cv.drawRect(R(0, 1200, W, H), grad_paint(1200, H, "#E63946", "#A82634"))
    for r in range(0, 13):
        for c in range(0, 12):
            if (r + c) % 2 == 0:
                cv.drawRect(R(c * 100 - 20, 1224 + r * 60, c * 100 + 80, 1284 + r * 60), fill("#FFFFFF", 45))
    cv.drawRect(R(0, 1200, W, 1226), fill("#FFFFFF", 80))
    cv.drawLine(0, 1200, W, 1200, stroke(OUT, 6))
    if pizza:
        oval(cv, 540, 1390, 330, 104, fill("#FFFFFF", 60))
        oval(cv, 540, 1380, 300, 94, fill("#E9A14B"))
        oval(cv, 540, 1380, 300, 94, stroke(OUT, 6))
        oval(cv, 540, 1376, 266, 78, fill("#FFD36B"))
        for (px, py) in [(430, 1356), (540, 1334), (650, 1360), (480, 1408), (600, 1410), (380, 1392), (700, 1398)]:
            oval(cv, px, py, 28, 14, fill("#D7263D"))
            oval(cv, px, py, 28, 14, stroke(OUT, 3))
        for a in (-0.55, 0.0, 0.55):
            cv.drawLine(540 - math.cos(a) * 250, 1376 - math.sin(a) * 66, 540 + math.cos(a) * 250,
                        1376 + math.sin(a) * 66, stroke("#C8862F", 4, 180))


def prop_ball(cv, x, y, r, t):
    cv.save()
    cv.translate(x, y + math.sin(t * 2) * 3)
    oval(cv, 0, 0, r, r, fill("#FF8A1F"))
    cv.save()
    cv.clipPath(skia.Path().addOval(R(-r, -r, r, r)), doAntiAlias=True)
    cv.drawLine(0, -r, 0, r, stroke(OUT, 6))
    cv.drawLine(-r, 0, r, 0, stroke(OUT, 6))
    for sx in (-1, 1):
        a = skia.Path()
        a.moveTo(sx * r * 0.55, -r)
        a.quadTo(sx * r * 0.1, 0, sx * r * 0.55, r)
        cv.drawPath(a, stroke(OUT, 6))
    cv.restore()
    oval(cv, 0, 0, r, r, stroke(OUT, 7))
    oval(cv, -r * 0.35, -r * 0.4, r * 0.18, r * 0.12, fill("#FFFFFF", 110))
    cv.restore()


def prop_poll(cv, opts, votes, winner, t):
    text(cv, "YOU VOTED!", 540, 330, 132, "#FFE14D", "#2B1730", 0.16)
    text(cv, "LAST EPISODE'S POLL", 540, 412, 52, "#FFFFFF", OUT, 0.2)
    cols = {"A": "#FF5A5F", "B": "#2FA8FF", "C": "#22C55E"}
    for i, letter in enumerate("ABC"):
        t0 = 0.1 + i * 0.18
        if t < t0:
            continue
        pct = votes[letter]
        win = letter == winner
        glow = clamp((t - 1.9) * 3)
        k = bounce((t - t0) * 4)
        if win:
            k *= 1 + glow * (0.04 + 0.015 * math.sin(t * 7))
        else:
            k *= 1 - 0.04 * glow
        grow = ease((t - 0.35 - i * 0.18) / 1.0)
        cv.save()
        cv.translate(540, 500 + i * 330 + 140)
        cv.scale(k, k)
        if win and glow > 0:
            rrect(cv, -482, -162, 482, 162, 56, fill("#FFD23F", int(230 * glow)))
        rrect(cv, -460, -140, 460, 140, 44, fill(cols[letter]))
        rrect(cv, -460, -140, 460, 140, 44, stroke(OUT, 7))
        oval(cv, -390, -62, 44, 44, fill("#FFFFFF"))
        oval(cv, -390, -62, 44, 44, stroke(OUT, 5))
        text(cv, letter, -390, -42, 58, cols[letter], None)
        for j, ln in enumerate(wrap(opts[letter], 40, 690)[:2]):
            text(cv, ln, -322, -64 + j * 46, 40, "#FFFFFF", OUT, 0.18, align="left")
        rrect(cv, -420, 28, 420, 104, 38, fill("#FFFFFF", 90))
        w = max(10.0, 840 * (pct / 60.0) * grow)
        rrect(cv, -420, 28, -420 + w, 104, 38, fill("#FFFFFF"))
        text(cv, f"{int(round(pct * grow))}%", -420 + max(w, 150) - 22, 90, 56, cols[letter], None, align="right")
        if win and glow > 0:
            cv.save()
            cv.translate(310, -150)
            cv.rotate(-8)
            cv.scale(glow, glow)
            text(cv, "WINNER!", 0, 0, 56, "#FFE14D", OUT, 0.22)
            cv.restore()
        cv.restore()
    if t > 2.5:
        k = 1 + 0.04 * math.sin(t * 6)
        cv.save()
        cv.translate(540, 1590)
        cv.scale(k, k)
        text(cv, "WHAT HAPPENED NEXT...", 0, 0, 58, "#FFFFFF", OUT, 0.2)
        cv.restore()


def prop_whisper(cv, label, x, y, t, delay):
    if t < delay:
        return
    k = bounce((t - delay) * 4)
    fade = clamp(1 - (t - delay - 1.2) * 2)
    if fade <= 0:
        return
    cv.save()
    cv.translate(x, y + math.sin(t * 2 + x) * 5)
    cv.scale(k, k)
    tw = skia.Font(TF, 40).measureText(label)
    rrect(cv, -tw / 2 - 30, -46, tw / 2 + 30, 36, 30, fill("#FFFFFF", int(235 * fade)))
    rrect(cv, -tw / 2 - 30, -46, tw / 2 + 30, 36, 30, stroke(OUT, 5, int(255 * fade)))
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


def prop_phone(cv, sc, lt, typing):
    cx, pw, phh = 540, 700, 960
    top = 560 + (1 - ease((lt - sc["phone_t0"]) / 0.45)) * 1300
    l = cx - pw / 2
    rrect(cv, l - 6, top - 6, l + pw + 6, top + phh + 6, 76, fill("#14142B"))
    rrect(cv, l + 12, top + 12, l + pw - 12, top + phh - 12, 62, fill("#F5F7FF"))
    rrect(cv, l + 12, top + 12, l + pw - 12, top + 120, 62, fill("#FFFFFF"))
    cv.drawRect(R(l + 12, top + 70, l + pw - 12, top + 120), fill("#FFFFFF"))
    rrect(cv, cx - 70, top + 26, cx + 70, top + 50, 12, fill("#14142B"))
    text(cv, "Messages", cx, top + 105, 40, "#2B1730", None)
    y = top + 160
    for who, msg, t0 in sc["msgs"]:
        age = lt - t0
        if age < 0:
            continue
        k = bounce(age * 5)
        C = CHARS[who]
        lines = wrap(msg, 42, 430)
        bh = 40 + len(lines) * 52
        cv.save()
        cv.translate(l + 40, y)
        cv.scale(1, k)
        right = (who == "ethan")
        ax = 590 if right else 36
        oval(cv, ax, 36, 36, 36, fill(C["tag"]))
        oval(cv, ax, 36, 36, 36, stroke(OUT, 4))
        text(cv, C["name"][0], ax, 52, 40, "#FFFFFF", OUT, 0.15)
        bc = {"lily": "#FFE9A0", "sophia": "#FFC2DA", "ethan": "#BFE0FF"}.get(who, "#FFFFFF")
        bx0, bx1 = (50, 550) if right else (90, 590)
        rrect(cv, bx0, 0, bx1, bh, 34, fill(bc))
        rrect(cv, bx0, 0, bx1, bh, 34, stroke(OUT, 4))
        for j, ln in enumerate(lines):
            text(cv, ln, bx0 + 28, 50 + j * 52, 42, "#2B1730", None, align="left")
        cv.restore()
        y += bh + 26
    if typing:
        C = CHARS[typing]
        cv.save()
        cv.translate(l + 40, y)
        oval(cv, 36, 36, 36, 36, fill(C["tag"]))
        oval(cv, 36, 36, 36, 36, stroke(OUT, 4))
        text(cv, C["name"][0], 36, 52, 40, "#FFFFFF", OUT, 0.15)
        rrect(cv, 90, 0, 250, 76, 38, fill("#E5E7F2"))
        rrect(cv, 90, 0, 250, 76, 38, stroke(OUT, 4))
        for i in range(3):
            yy = 38 - abs(math.sin(lt * 7 - i * 0.7)) * 12
            oval(cv, 126 + i * 36, yy, 10, 10, fill("#7A7F9E"))
        cv.restore()


def prop_vote(cv, opts, t, vtime, follow="FOLLOW FOR PART 2"):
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
        text(cv, follow, 0, 0, 56, "#FFFFFF", OUT, 0.2)
        cv.restore()

# ----------------------------------------------------------------------------
# AUDIO: voices, sound effects, music
# ----------------------------------------------------------------------------
# Three clearly different young voices.
# The main engine is Kokoro (free, runs on the GitHub computer, sounds much more natural).
# If it ever fails, the script falls back to Microsoft edge-tts voices, then to robot voices.
#   k_speed = how fast they talk (bigger = more energetic)
#   k_shift = pitch (1.00 = normal, 1.08 = higher and lighter)
# TIP: run the workflow with mode "voice_samples" to hear lots of voices and pick favourites,
# then change the "kokoro" name for that character below.
VOICES = {
    "ethan": dict(kokoro="am_eric", k_speed=1.0, k_shift=1.04,
                  edge=["en-US-BrianMultilingualNeural", "en-US-AndrewMultilingualNeural", "en-US-BrianNeural"],
                  rate="+8%", pitch="+8Hz", esp="-v en-us+m3 -s 172 -p 50"),
    "lily": dict(kokoro="af_bella", k_speed=1.03, k_shift=1.05,
                 edge=["en-US-AvaMultilingualNeural", "en-US-EmmaMultilingualNeural", "en-US-AriaNeural"],
                 rate="+10%", pitch="+16Hz", esp="-v en-us+f3 -s 190 -p 85"),
    "max": dict(kokoro="am_michael", k_speed=1.0, k_shift=1.02,
                edge=["en-US-AndrewMultilingualNeural", "en-US-EricNeural", "en-US-GuyNeural"],
                rate="+4%", pitch="+2Hz", esp="-v en-us+m1 -s 165 -p 38"),
    "sophia": dict(kokoro="bf_alice", k_speed=0.97, k_shift=1.02,
                   edge=["en-GB-LibbyNeural", "en-IE-EmilyNeural", "en-US-MichelleNeural"],
                   rate="+2%", pitch="+12Hz", esp="-v en-gb+f2 -s 168 -p 62"),
}
KOKORO_URLS = {
    "kokoro-v1.0.onnx": "https://github.com/thewh1teagle/kokoro-onnx/releases/download/model-files-v1.0/kokoro-v1.0.onnx",
    "voices-v1.0.bin": "https://github.com/thewh1teagle/kokoro-onnx/releases/download/model-files-v1.0/voices-v1.0.bin",
}
KOKORO = None
KOKORO_OK = True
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


def save_mono_wav(path, samples, sr):
    pcm = (np.clip(np.asarray(samples, dtype=np.float32), -1, 1) * 32767).astype(np.int16)
    with wave.open(path, "wb") as w:
        w.setnchannels(1)
        w.setsampwidth(2)
        w.setframerate(sr)
        w.writeframes(pcm.tobytes())


def kokoro_load():
    global KOKORO, KOKORO_OK
    if KOKORO is not None or not KOKORO_OK:
        return KOKORO
    try:
        from kokoro_onnx import Kokoro
        mdir = os.path.join(WORK, "models")
        os.makedirs(mdir, exist_ok=True)
        for fn, url in KOKORO_URLS.items():
            p = os.path.join(mdir, fn)
            if not os.path.exists(p):
                print("  downloading the voice model (one time):", fn)
                urllib.request.urlretrieve(url, p)
        KOKORO = Kokoro(os.path.join(mdir, "kokoro-v1.0.onnx"), os.path.join(mdir, "voices-v1.0.bin"))
    except Exception as e:  # noqa
        KOKORO_OK = False
        print("  Kokoro voices are not available:", type(e).__name__, e)
    return KOKORO


def kokoro_to_wav(voice, text, speed, shift, out):
    k = kokoro_load()
    if k is None:
        return False
    try:
        samples, sr = k.create(text, voice=voice, speed=max(0.5, speed / shift),
                               lang="en-gb" if voice.startswith("b") else "en-us")
        tmp = out + ".raw.wav"
        save_mono_wav(tmp, samples, sr)
        af = f"asetrate={int(sr * shift)},aresample={SR}"
        subprocess.run(["ffmpeg", "-y", "-loglevel", "error", "-i", tmp, "-af", af, "-ar", str(SR), "-ac", "1", out],
                       check=True)
        return True
    except Exception as e:  # noqa
        print("  Kokoro failed:", type(e).__name__, e)
        return False


async def _edge(txt, voice, rate, pitch, out):
    import edge_tts
    c = edge_tts.Communicate(txt, voice, rate=rate, pitch=pitch)
    await asyncio.wait_for(c.save(out), 30)


def tighten(d, gap=0.2):
    """Cuts long silences inside a sentence so the voice flows and keeps going."""
    win = int(0.012 * SR)
    e = np.sqrt(np.convolve(d ** 2, np.ones(win) / win, mode="same"))
    quiet = e < (0.05 * np.percentile(e, 95) + 1e-5)
    keep = int(gap * SR)
    edges = np.flatnonzero(np.diff(np.concatenate(([0], quiet.astype(int), [0]))))
    out, pos = [], 0
    for a, b in zip(edges[0::2], edges[1::2]):
        if b - a > keep + int(0.04 * SR):
            out.append(d[pos:a + keep // 2])
            pos = b - keep // 2
    out.append(d[pos:])
    return np.concatenate(out) if out else d


def synth(who, line):
    global EDGE_OK
    os.makedirs(WORK, exist_ok=True)
    V = VOICES[who]
    speed = line.get("speed", V["k_speed"])
    shift = line.get("shift", V["k_shift"])
    rate = line.get("rate", V["rate"])
    pitch = line.get("pitch", V["pitch"])
    key = hashlib.md5(f"v4|{who}|{line['text']}|{speed}|{shift}|{rate}|{pitch}|{V['kokoro']}|{KOKORO_OK}|{EDGE_OK}"
                      .encode()).hexdigest()[:12]
    wavp = os.path.join(WORK, f"voice_{key}.wav")
    if not os.path.exists(wavp):
        done = kokoro_to_wav(V["kokoro"], line["text"], speed, shift, wavp)
        if done:
            print(f"  voice ok  {who:6s} kokoro:{V['kokoro']}")
        if not done and EDGE_OK:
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
                save_mono_wav(wavp, np.zeros(int(1.6 * SR)), SR)
    d = read_wav(wavp)
    idx = np.where(np.abs(d) > 0.012)[0]
    if len(idx):
        d = d[max(0, idx[0] - int(0.03 * SR)): idx[-1] + int(0.06 * SR)]
    d = tighten(d)
    rms = float(np.sqrt(np.mean(d ** 2)) + 1e-6)
    return np.clip(d * (0.13 / rms), -0.98, 0.98).astype(np.float32)


def voice_samples():
    """Makes a short sample for lots of voices so you can listen and choose."""
    out = os.path.join(OUTDIR, "voice_samples")
    os.makedirs(out, exist_ok=True)
    lines = {"ethan": "Maybe I'll tell you after practice. Okay, maybe not.",
             "lily": "Hey Ethan, why are you hiding your hand? Wait, are those dance tickets?",
             "sophia": "I know you probably hate me, but I came back for you."}
    girls = ["af_bella", "af_jessica", "af_heart", "af_sarah", "af_nova", "af_sky", "af_river", "af_nicole",
             "bf_alice", "bf_isabella", "bf_lily", "bf_emma"]
    boys = ["am_eric", "am_liam", "am_puck", "am_michael", "am_adam", "bm_lewis"]
    for who, txt in lines.items():
        for v in (boys if who == "ethan" else girls):
            path = os.path.join(out, f"kokoro_{who}__{v}.wav")
            if kokoro_to_wav(v, txt, VOICES[who]["k_speed"], VOICES[who]["k_shift"], path):
                print("sample ok:", path)
    extra = ["en-US-AvaMultilingualNeural", "en-US-EmmaMultilingualNeural", "en-US-BrianMultilingualNeural",
             "en-US-AndrewMultilingualNeural", "en-US-AriaNeural", "en-US-JennyNeural", "en-GB-LibbyNeural",
             "en-IE-EmilyNeural", "en-US-MichelleNeural"]
    for who, txt in lines.items():
        for v in extra:
            path = os.path.join(out, f"edge_{who}__{v}.mp3")
            try:
                asyncio.run(_edge(txt, v, VOICES[who]["rate"], VOICES[who]["pitch"], path))
                print("sample ok:", path)
            except Exception as e:  # noqa
                print("skip", v, type(e).__name__)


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
    return np.convolve(out, np.ones(3) / 3, mode="same")


def tt(n):
    return np.arange(int(n * SR)) / SR


def sfx_make(name):
    if name == "whoosh":
        t = tt(0.6)
        n = np.random.RandomState(2).randn(len(t))
        n = np.convolve(n, np.ones(40) / 40, mode="same")
        return n * np.sin(np.pi * t / 0.6) ** 2 * 1.3
    if name == "buzz":
        t = tt(0.55)
        g = ((t % 0.28) < 0.14).astype(float)
        return np.sign(np.sin(2 * np.pi * 150 * t)) * 0.2 * g * np.exp(-t * 1.2)
    if name == "ding":
        t = tt(0.8)
        return (np.sin(2 * np.pi * 988 * t) + 0.5 * np.sin(2 * np.pi * 1480 * t)) * np.exp(-t * 6) * 0.35
    if name == "pop":
        t = tt(0.15)
        return np.sin(2 * np.pi * (500 + 1800 * t) * t) * np.exp(-t * 25) * 0.4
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
        t = tt(0.9)
        n = np.random.RandomState(3).randn(len(t))
        n = np.convolve(n, np.ones(10) / 10, mode="same")
        thud = np.sin(2 * np.pi * 120 * t) * np.exp(-t * 14) * 0.5
        return n * np.exp(-t * 6) * 0.9 + thud
    if name == "bell":
        t = tt(1.0)
        return (np.sin(2 * np.pi * 784 * t) * np.exp(-t * 5) + np.where(t > 0.28, np.sin(2 * np.pi * 659 * (t - 0.28)) * np.exp(-(t - 0.28) * 5), 0)) * 0.35
    if name == "rise":
        t = tt(1.2)
        return np.sin(2 * np.pi * np.cumsum(180 + 600 * t ** 2) / SR) * t ** 2 * 0.2
    if name == "swell":
        t = tt(1.6)
        return np.sin(2 * np.pi * 110 * t) * np.sin(np.pi * t / 1.6) ** 2 * 0.4
    return np.zeros(100)


def midi(m):
    return 440.0 * 2 ** ((m - 69) / 12.0)


def piano(m, dur, vol, decay=3.0):
    f = midi(m)
    t = tt(dur)
    sig = np.zeros(len(t))
    for k, a in ((1, 1.0), (2, 0.45), (3, 0.22), (4, 0.1), (5, 0.05)):
        sig += a * np.sin(2 * np.pi * f * k * t)
        sig += 0.5 * a * np.sin(2 * np.pi * f * 1.003 * k * t)
    envl = np.exp(-t * decay) * (1 - np.exp(-t * 90))
    return sig * envl * vol


def put(out, s0, snd):
    n = len(out)
    if s0 >= n or s0 < 0:
        return
    out[s0:s0 + len(snd)] += snd[:max(0, n - s0)]


LOFI = [[48, 55, 59, 64], [45, 52, 55, 60], [50, 57, 60, 65], [43, 50, 53, 59]]     # Cmaj7 Am7 Dm7 G7 (bass,3 notes)
LOFI_TOP = [[64, 67, 71, 74], [60, 64, 67, 72], [62, 65, 69, 72], [59, 62, 65, 67]]
SAD = [[45, 52, 57, 60, 64], [41, 48, 53, 57, 60], [48, 55, 60, 64, 67], [43, 50, 55, 59, 62]]   # Am F C G


def music_segment(mood, dur):
    n = int(dur * SR)
    out = np.zeros(n)
    if mood in ("silent", None):
        return out
    if mood == "bright":
        bpm = 88.0
        beat = 60 / bpm
        i = 0
        while i * beat * 0.5 < dur:
            bar = int(i // 8) % 4
            step = i % 8
            s0 = int(i * beat * 0.5 * SR)
            if step == 0:
                for nn in LOFI_TOP[bar][:3]:
                    put(out, s0, piano(nn, 2.2, 0.05, 2.2))
                put(out, s0, piano(LOFI[bar][0], 1.6, 0.11, 2.0))
            elif step in (3, 5, 7):
                put(out, s0, piano(LOFI_TOP[bar][(step // 2) % 4] + 12, 0.9, 0.035, 4.0))
            if step in (0, 4):
                k = tt(0.16)
                put(out, s0, np.sin(2 * np.pi * (100 * np.exp(-k * 22) + 44) * k) * np.exp(-k * 20) * 0.10)
            if step in (2, 6):
                k = tt(0.14)
                nz = np.random.RandomState(i).randn(len(k))
                nz = nz - np.convolve(nz, np.ones(6) / 6, mode="same")
                put(out, s0, nz * np.exp(-k * 28) * 0.05)
            if step % 2 == 1:
                k = tt(0.05)
                nz = np.random.RandomState(i + 99).randn(len(k))
                put(out, s0, nz * np.exp(-k * 90) * 0.018)
            i += 1
    elif mood == "sad":
        step = 0.62
        i = 0
        while i * step < dur:
            ch = SAD[int(i // 8) % 4]
            s0 = int(i * step * SR)
            nn = ch[[1, 2, 3, 4, 3, 2, 3, 2][i % 8]] + 12
            put(out, s0, piano(nn, 1.6, 0.07, 2.4))
            if i % 8 == 0:
                put(out, s0, piano(ch[0], 3.2, 0.12, 1.2))
            i += 1
    elif mood in ("tense", "tense_soft", "hush"):
        t = tt(dur)
        amp = {"tense": 0.05, "tense_soft": 0.035, "hush": 0.02}[mood]
        out += (np.sin(2 * np.pi * 110 * t) + 0.6 * np.sin(2 * np.pi * 164.8 * t) +
                0.35 * np.sin(2 * np.pi * 261.6 * t)) * amp * (0.75 + 0.25 * np.sin(2 * np.pi * 0.35 * t))
        if mood != "hush":
            j = 0
            while j * 1.1 < dur:
                s0 = int(j * 1.1 * SR)
                k = tt(0.2)
                put(out, s0, np.sin(2 * np.pi * 50 * k) * np.exp(-k * 14) * 0.08)
                if j % 3 == 1:
                    put(out, s0, piano(76, 1.4, 0.025, 3.0))
                j += 1
    fade = min(int(0.4 * SR), n // 2)
    if fade > 0:
        out[:fade] *= np.linspace(0, 1, fade)
        out[-fade:] *= np.linspace(1, 0, fade)
    return out


def reverb(sig, wet=0.28, length=1.3):
    ir_t = tt(length)
    ir = np.random.RandomState(4).randn(len(ir_t)) * np.exp(-ir_t * 3.2)
    ir = np.convolve(ir, np.ones(5) / 5, mode="same")
    ir /= np.abs(ir).sum() + 1e-9
    nfft = 1 << (len(sig) + len(ir) - 1).bit_length()
    y = np.fft.irfft(np.fft.rfft(sig, nfft) * np.fft.rfft(ir, nfft), nfft)[:len(sig)]
    return sig * (1 - wet) + y * wet * 6


def mix_audio(scenes, total):
    n = int((total + 0.4) * SR)
    voice = np.zeros(n)
    fx = np.zeros(n)
    mus = np.zeros(n)
    runs = []
    for sc in scenes:
        for b in sc["beats"]:
            s0 = int((sc["start"] + b["lstart"]) * SR)
            if "wav" in b:
                v0 = s0 + int(b["pre"] * SR)
                put(voice, v0, b["wav"])
            for off, name, gain in b.get("sfx", []):
                put(fx, s0 + int(off * SR), sfx_make(name) * gain)
            a, e = sc["start"] + b["lstart"], sc["start"] + b["lstart"] + b["dur"]
            mood = b.get("mood", sc.get("mood", "silent"))
            if runs and runs[-1][2] == mood and abs(runs[-1][1] - a) < 0.9:
                runs[-1][1] = e
            else:
                runs.append([a, e, mood])
    for a, e, mood in runs:
        m = music_segment(mood, e - a + 0.4)
        put(mus, int(a * SR), m)
    mus = reverb(mus)
    nz = np.abs(mus) > 1e-4
    if nz.any():
        mus *= 0.020 / (np.sqrt(np.mean(mus[nz] ** 2)) + 1e-9)       # quiet background music
    duck = np.convolve(np.abs(voice), np.ones(int(0.3 * SR)) / int(0.3 * SR), mode="same")
    mus *= 1 - 0.5 * np.clip(duck * 10, 0, 1)
    mix = voice + fx * 0.55 + mus
    mix = np.tanh(mix * 1.15) / np.tanh(1.15)
    mix = mix / (np.abs(mix).max() + 1e-6) * 0.92
    return mix.astype(np.float32)


def write_wav(path, sig):
    stereo = np.stack([sig, sig], 1)
    with wave.open(path, "wb") as w:
        w.setnchannels(2)
        w.setsampwidth(2)
        w.setframerate(SR)
        w.writeframes((stereo * 32767).astype(np.int16).tobytes())

# ----------------------------------------------------------------------------
# EPISODE 1
# ----------------------------------------------------------------------------
XF = 0.45   # length of the soft dissolve between scenes (seconds)

TILT = {"curious": 6, "sad": -4, "hurt": -3, "hurt_smile": -4, "teasing": 5, "flustered": -4,
        "worried": -3, "smirk": 3, "soft": -2, "nervous": 2, "heartbroken": -5, "cry": -6, "forced_smile": -3}


def episode1():
    E, L, S = "ethan", "lily", "sophia"
    tk = lambda: ("tickets", dict(anchor=E, dx=235, dy=250, s=0.7, shake=True))  # noqa

    # ---- 1. HOOK (one steady shot, no cuts) ---------------------------------
    hook = dict(
        bg="hallway", blur=9, mood="tense_soft", fade_in=False,
        cast={E: dict(x=.5, y=760, s=1.0, e="nervous")},
        beats=[
            dict(say=dict(who=E, text="I was about to ask my best friend to the dance.", vo=True), pre=0.1,
                 cam=(E, 1.75, 0.06), props=[tk()], sfx=[(0.0, "heart", 0.3)], expr={E: "nervous"}),
            dict(say=dict(who=E, text="Then my ex walked back in.", vo=True), cam=(E, 1.9, 0.05), cover=True,
                 expr={E: "shocked"}, props=[tk()], sfx=[(0.0, "swell", 0.35)], pad=0.3,
                 pops=[("?!", dict(x=800, y=430, size=150, color="#FFE14D", t0=0.25))]),
        ])

    # ---- 2. THE HALLWAY (one scene: Lily walks in and out, Sophia walks in) --------
    hall = dict(
        bg="hallway", blur=6, mood="bright",
        cast={E: dict(x=.70, y=880, s=.8, e="nervous"),
              L: dict(x=-.35, y=880, s=.8, e="curious"),
              S: dict(x=-.40, y=880, s=.8, e="cold")},
        beats=[
            dict(say=dict(who=L, text="Hey Ethan, why are you hiding your hand?"), pre=0.85, cam=("wide", 1.0, 0.04),
                 move={L: dict(x=.28, t=(0, 0.8))}, expr={L: "curious", E: "nervous"}),
            dict(say=dict(who=E, text="What? I'm not hiding anything!", speed=1.02), cam=(E, 1.6, 0.04),
                 expr={E: "nervous", L: "curious"}),
            dict(say=dict(who=L, text="Wait, are those dance tickets, two of them? So who's the lucky girl?", speed=1.06),
                 cam=(L, 1.6, 0.04), expr={L: "excited", E: "nervous"}, sfx=[(0.0, "pop", 0.4)],
                 props=[("tickets", dict(anchor=L, dx=140, dy=330, s=0.62, shake=False))]),
            dict(say=dict(who=E, text="Maybe I'll tell you after practice."), cam=(E, 1.7, 0.04),
                 expr={E: "smirk", L: "curious"}),
            dict(say=dict(who=L, text="Rude! Okay, mystery boy, I'll be right back, so don't run away!", speed=1.06),
                 cam=(L, 1.55, 0.03), expr={L: [(0, "teasing"), (2.3, "flustered")], E: "smirk"},
                 move={L: dict(x=-.40, t=(2.7, "end"))}, pad=0.3),
            dict(say=dict(who=E, text="She smiled at me, and I knew today was the day.", vo=True), cam=(E, 1.8, 0.05),
                 expr={E: "hopeful"}, pad=0.15),
            # Sophia walks in, everything goes quiet
            dict(dur=2.5, mood="hush", cam=(S, 1.3, 0.04), tint=("#1E2A78", 55),
                 move={S: dict(x=.28, t=(0.15, 2.2), slow=True)},
                 expr={S: "cold", E: [(0, "hopeful"), (1.7, "shocked")]},
                 sfx=[(0.0, "whoosh", 0.25)],
                 whispers=[("Is that... Sophia?", 300, 560, 0.7), ("She's BACK?!", 790, 700, 1.2)]),
            dict(say=dict(who=E, text="Sophia?"), mood="hush", cam=(E, 1.7, 0.05), expr={E: "shocked", S: "cold"},
                 tint=("#1E2A78", 55), sfx=[(0.0, "heart", 0.3)]),
            dict(say=dict(who=S, text="Hi, Ethan."), mood="sad", cam=(S, 1.7, 0.04), expr={S: "soft", E: "nervous"},
                 tint=("#1E2A78", 40)),
            dict(say=dict(who=E, text="You left for six months, no call, nothing."), mood="sad", cam=(E, 1.6, 0.04),
                 expr={E: "hurt", S: "soft"}, tint=("#1E2A78", 40)),
            dict(say=dict(who=S, text="I know you probably hate me, but I came back for you."), mood="sad",
                 cam=(S, 1.9, 0.05), expr={S: [(0, "sad"), (2.4, "soft")], E: "hurt"}, tint=("#1E2A78", 40),
                 look={S: 0.8}),
            dict(say=dict(who=E, text="Why now?"), mood="sad", cam=(E, 1.6, 0.03), expr={E: "worried", S: "cold"},
                 tint=("#1E2A78", 40)),
            dict(say=dict(who=S, text="Not here."), mood="tense", cam=(S, 1.75, 0.03), expr={S: "sad", E: "worried"},
                 tint=("#1E2A78", 40), pad=0.45),
        ])

    # ---- 3. LILY HEARS EVERYTHING (she gets really sad) -------------------------------------
    corner = dict(
        bg="hallway", blur=7, mood="sad", corner=True,
        cast={L: dict(x=.42, y=800, s=1.3, e="shocked")},
        beats=[
            dict(dur=1.3, fixed=True, cam=(L, 1.12, 0.03), expr={L: "shocked"}, tint=("#0A2A6E", 35),
                 sfx=[(0.0, "heart", 0.35)], look={L: -0.9}),
            dict(dur=1.4, fixed=True, cam=(L, 1.2, 0.03), expr={L: [(0, "shocked"), (0.5, "heartbroken")]},
                 tint=("#0A2A6E", 40), look={L: -0.7}),
            dict(dur=1.9, fixed=True, cam=(L, 1.3, 0.03), expr={L: "cry"}, tint=("#0A2A6E", 45),
                 look={L: -0.2}),
        ])

    # ---- 4. THAT NIGHT: TWO MESSAGES -----------------------------------------------
    msg1 = "Hey, pizza tomorrow? You still haven't told me who the lucky girl is!"
    night = dict(
        bg="bedroom", blur=4, mood="sad",
        cast={E: dict(x=.5, y=340, s=.95, e="worried")},
        beats=[
            dict(dur=1.5, cam=("wide", 1.0, 0.03), expr={E: "worried"},
                 props=[("tickets", dict(anchor=E, dx=280, dy=330, s=0.6, shake=False))],
                 pops=[("THAT NIGHT...", dict(x=540, y=1450, size=84, color="#FFFFFF", t0=0.2))]),
            dict(dur=1.1, phone=True, typing=(L, 1.0), expr={E: "curious"}, cam=("wide", 1.0, 0.0),
                 sfx=[(0.0, "buzz", 0.7)]),
            dict(say=dict(who=L, text=msg1, rate="+8%"), phone=True, sub=False, pre=0.25, expr={E: "happy"},
                 msg=dict(who=L, text=msg1, at="voice"), cam=("wide", 1.0, 0.0), sfx=[(0.2, "ding", 0.7)]),
            dict(dur=1.2, mood="tense", phone=True, typing=(L, 0.55), expr={E: "nervous"}, cam=("wide", 1.0, 0.0)),
            dict(say=dict(who=S, text="Old basketball court, nine tonight. Please come, I'll tell you everything.",
                          speed=0.98),
                 mood="tense", phone=True, sub=False, pre=0.6, expr={E: "shocked"},
                 msg=dict(who=S, text="Old basketball court. 9 PM tonight. Please come. I'll tell you everything.",
                          at="voice"),
                 cam=("wide", 1.0, 0.0), sfx=[(0.0, "buzz", 0.7), (0.55, "ding", 0.7)]),
            dict(dur=1.3, mood="tense", phone=True, expr={E: "worried"}, look={E: [-0.7]},
                 cam=("wide", 1.0, 0.0), sfx=[(0.0, "heart", 0.4)]),
        ])

    # ---- 5. VOTE ----------------------------------------------------------------
    vote = dict(
        bg="vote", blur=0, mood="tense_soft",
        cast={E: dict(x=.5, y=330, s=.95, e="worried")},
        beats=[dict(say=dict(who=E, text="Comment A, B or C, I really don't know what to do.", vo=True),
                    vote=True, sub=False, pad=1.9, fixed=True, expr={E: "worried"}, cam=("wide", 1.0, 0.0),
                    sfx=[(0.0, "rise", 0.25)])])

    return dict(
        title="She Came Back at the Worst Time - Episode 1",
        file="episode_01",
        options={"A": "Go meet Sophia tonight.",
                 "B": "Ignore Sophia and reply to Lily like nothing happened.",
                 "C": "Call Lily now and tell her Sophia is back."},
        scenes=[hook, hall, corner, night, vote])



# ----------------------------------------------------------------------------
# EPISODE 2  (viewers chose B: Ethan ignores Sophia and texts Lily like nothing happened)
# ----------------------------------------------------------------------------
def episode2():
    E, L, S, M = "ethan", "lily", "sophia", "max"
    sophia_msg = "Old basketball court. 9 PM tonight. Please come. I'll tell you everything."
    ball = lambda: ("ball", dict(x=540, y=1180, r=118))  # noqa
    wide = ("wide", 1.0, 0.0)

    # ---- 0. POLL RECAP from Episode 1 ---------------------------------------------------
    poll = dict(
        bg="vote", blur=0, mood="bright", fade_in=False,
        cast={E: dict(x=.5, y=-1500, s=.5, e="neutral")},
        beats=[dict(say=dict(who=E, text="You voted B. So, here's what happened.", vo=True), pre=0.15, pad=0.9,
                    dur=4.0, fixed=True, poll=True, sub=False, cam=wide,
                    sfx=[(0.1, "pop", 0.4), (1.9, "ding", 0.55)])])

    # ---- 1. NIGHT: Ethan answers Lily, ignores Sophia -------------------------------
    night = dict(
        bg="bedroom", blur=4, mood="tense_soft",
        cast={E: dict(x=.5, y=340, s=.95, e="worried")},
        beats=[
            dict(say=dict(who=E, text="Sophia asked me to meet her. And I didn't go.", vo=True), pre=0.1,
                 phone=True, msg=dict(who=S, text=sophia_msg, at=-5), expr={E: "worried"},
                 cam=("wide", 1.0, 0.03), sfx=[(0.0, "heart", 0.3)]),
            dict(say=dict(who=E, text="Pizza tomorrow, yes! Still not telling you who the lucky girl is.", speed=1.02),
                 phone=True, sub=False, expr={E: "nervous"}, cam=wide, sfx=[(0.1, "pop", 0.4)],
                 msg=dict(who=E, text="Pizza tomorrow, yes! Still not telling you who the lucky girl is.", at="voice")),
            dict(say=dict(who=L, text="Boo! Fine. See you at five!", speed=1.06), phone=True, sub=False, pre=0.45,
                 expr={E: "happy"}, cam=wide, sfx=[(0.4, "ding", 0.6)],
                 msg=dict(who=L, text="Boo! Fine. See you at five!", at="voice")),
            dict(dur=1.6, phone=True, typing=(S, 0.5), expr={E: "worried"}, cam=wide, mood="tense",
                 sfx=[(0.0, "buzz", 0.6)],
                 pops=[("8:58 PM", dict(x=540, y=1650, size=84, color="#FFFFFF", t0=0.1))]),
        ])

    # ---- 2. THE COURT: Sophia waits alone -------------------------------------------------
    court = dict(
        bg="court", blur=3, mood="sad",
        cast={S: dict(x=.5, y=760, s=1.1, e="soft")},
        beats=[
            dict(dur=1.2, cam=(S, 1.25, 0.03), expr={S: "soft"}, props=[ball()],
                 pops=[("9:00 PM", dict(x=540, y=330, size=96, color="#FFE14D", t0=0.2))]),
            dict(say=dict(who=S, text="He's not coming."), cam=(S, 1.7, 0.04), expr={S: "sad"}, props=[ball()]),
            dict(say=dict(who=S, text="Of course he's not. Okay, then I'll find him tomorrow."), cam=(S, 1.8, 0.04),
                 expr={S: [(0, "sad"), (1.5, "cold")]}, props=[ball()], pad=0.45),
        ])

    # ---- 3. THE PIZZA PLACE ---------------------------------------------------------------
    pizza = dict(
        bg="pizza", blur=5, mood="bright", table=True,
        cast={L: dict(x=.2, y=880, s=.7, e="happy"), E: dict(x=.8, y=880, s=.7, e="nervous"),
              M: dict(x=1.4, y=820, s=.7, e="happy"), S: dict(x=1.4, y=820, s=.7, e="cold")},
        beats=[
            dict(say=dict(who=L, text="Okay, I'm so hungry! Who's ready for pizza?", speed=1.06), pre=0.85,
                 cam=(L, 1.6, 0.04), expr={L: "excited", E: "smirk"}),
            dict(say=dict(who=E, text="You're weirdly happy today.", speed=1.0), cam=(E, 1.6, 0.04),
                 expr={E: "smirk", L: "happy"}),
            dict(say=dict(who=L, text="I'm always happy! Where is our pizza?", speed=1.06), cam=(L, 1.6, 0.04),
                 expr={L: "teasing", E: "smirk"}),
            dict(say=dict(who=M, text="One pizza, extra cheese. Just how you like it, Lily."), pre=0.9,
                 move={M: dict(x=.5, t=(0, 0.75))}, cam=(M, 1.5, 0.03), props=[("pizza", {})],
                 expr={M: "happy", L: "flustered", E: "cold"}, sfx=[(0.0, "pop", 0.4)]),
            dict(say=dict(who=E, text="Who's that guy?"), cam=(E, 1.6, 0.03), props=[("pizza", {})],
                 move={M: dict(x=1.45, t=(0.3, "end"))}, expr={E: "cold", M: "happy", L: "flustered"}, pad=0.15),
            dict(say=dict(who=L, text="That's Max. He's new. He sits behind me in math."), cam=(L, 1.6, 0.03),
                 props=[("pizza", {})], expr={L: [(0, "flustered"), (2.0, "happy")], E: "cold"}),
            dict(say=dict(who=L, text="Why? Are you jealous?", speed=1.06), cam=(L, 1.6, 0.03),
                 props=[("pizza", {})], expr={L: "teasing", E: "nervous"}),
            dict(say=dict(who=E, text="What? No! I was just asking.", speed=1.06), cam=(E, 1.6, 0.03),
                 props=[("pizza", {})], expr={E: "nervous", L: "teasing"}),
            dict(say=dict(who=L, text="So, is there anything you want to tell me? Anything at all?"), mood="tense",
                 cam=(L, 1.85, 0.05), props=[("pizza", {})], expr={L: [(0, "soft"), (1.7, "forced_smile")],
                                                                    E: "nervous"}),
            dict(say=dict(who=E, text="No, nothing! Why?", speed=1.06), mood="tense", cam=(E, 1.7, 0.03),
                 props=[("pizza", {})], expr={E: "nervous", L: "forced_smile"}),
            dict(dur=1.9, mood="hush", cam=(S, 1.25, 0.03), props=[("pizza", {})], tint=("#1E2A78", 50),
                 move={S: dict(x=.5, t=(0.0, 1.5), slow=True)}, sfx=[(0.0, "bell", 0.6)],
                 expr={S: "cold", E: [(0, "nervous"), (1.0, "shocked")], L: "curious"}),
            dict(say=dict(who=S, text="Hi, Ethan. I waited for you last night."), mood="sad", cam=(S, 1.7, 0.04),
                 props=[("pizza", {})], tint=("#1E2A78", 40), expr={S: [(0, "soft"), (1.9, "sad")], E: "shocked"}),
            dict(say=dict(who=L, text="Last night?"), mood="tense", cam=(L, 1.9, 0.05), props=[("pizza", {})],
                 tint=("#1E2A78", 40), expr={L: "shocked", E: "worried", S: "sad"}, pad=0.5,
                 sfx=[(0.0, "heart", 0.35)]),
        ])

    # ---- 4. VOTE ----------------------------------------------------------------------------
    vote = dict(
        bg="vote", blur=0, mood="tense_soft",
        cast={E: dict(x=.5, y=330, s=.95, e="worried")},
        beats=[dict(say=dict(who=E, text="Comment A, B or C. I think I'm in so much trouble.", vo=True),
                    vote=True, sub=False, pad=1.9, fixed=True, expr={E: "worried"}, cam=wide,
                    sfx=[(0.0, "rise", 0.25)])])

    return dict(
        title="She Came Back at the Worst Time - Episode 2",
        file="episode_02",
        follow="FOLLOW FOR PART 3",
        options={"A": "Tell Lily the whole truth right now.",
                 "B": "Say you don't know what Sophia means.",
                 "C": "Walk outside with Sophia and talk alone."},
        poll=dict(options={"A": "Go meet Sophia tonight.",
                           "B": "Ignore Sophia and reply to Lily like nothing happened.",
                           "C": "Call Lily now and tell her Sophia is back."},
                  votes={"A": 31, "B": 49, "C": 20}, winner="B"),
        scenes=[poll, night, court, pizza, vote])


EPISODES = {1: episode1, 2: episode2}


# ----------------------------------------------------------------------------
# TIMELINE: voices -> timing -> positions / expressions / camera
# ----------------------------------------------------------------------------
def cam_target(focus, z, pos):
    if focus == "wide":
        cx, cy = W / 2, H / 2
    else:
        names = focus if isinstance(focus, (list, tuple)) and isinstance(focus[0], str) else [focus]
        xs = [pos[n][0] * W for n in names]
        ys = [pos[n][1] for n in names]
        cx = sum(xs) / len(xs)
        cy = sum(ys) / len(ys) + (0.5 - 0.37) * H / z
    cx = clamp(cx, W / 2 / z, W - W / 2 / z)
    cy = clamp(cy, H / 2 / z, H - H / 2 / z)
    return (cx, cy, z)


def compile_scene(sc):
    cast = sc["cast"]
    pos = {w: [c["x"], c["y"], c["s"]] for w, c in cast.items()}
    sc["segs"] = {w: [] for w in cast}
    cur_e = {w: c.get("e", "neutral") for w, c in cast.items()}
    sc["kf"] = {w: [(0.0, cur_e[w], 0.0)] for w in cast}
    sc["cams"], sc["msgs"] = [], []
    sc["phone_t0"] = None
    sc["lstarts"] = [b["lstart"] for b in sc["beats"]]
    for b in sc["beats"]:
        bs, d = b["lstart"], b["dur"]
        for w, m in b.get("move", {}).items():
            t0, t1 = m.get("t", (0, "end"))
            t1 = d if t1 == "end" else t1
            to = (m.get("x", pos[w][0]), m.get("y", pos[w][1]), m.get("s", pos[w][2]))
            sc["segs"][w].append((bs + t0, bs + t1, tuple(pos[w]), to, m.get("slow", False)))
            pos[w] = list(to)
        say = b.get("say")
        speaker = say["who"] if say else None
        vis = [w for w in cast if -0.2 < pos[w][0] < 1.2]

        def default_look(w):
            others = [o for o in vis if o != w]
            if w not in vis or not others:
                return 0.0
            if say and say.get("vo") and w == speaker:
                return 0.0
            tgt = speaker if (speaker and w != speaker and speaker in vis) else others[0]
            return clamp((pos[tgt][0] - pos[w][0]) * 2.5, -1, 1) * 0.8

        for w in cast:
            ex = b.get("expr", {}).get(w)
            lk = b.get("look", {}).get(w, default_look(w))
            if isinstance(lk, list):
                lk = lk[0]
            if ex is None:
                items = [(0.0, cur_e[w])]
            elif isinstance(ex, str):
                items = [(0.0, ex)]
            else:
                items = ex
            for t0, name in items:
                sc["kf"][w].append((bs + t0, name, lk))
                cur_e[w] = name
        focus, z, drift = b.get("cam", ("wide", 1.0, 0.0))
        sc["cams"].append((bs, bs + d, cam_target(focus, z, pos), drift))
        if b.get("phone") and sc["phone_t0"] is None:
            sc["phone_t0"] = bs
        if b.get("msg"):
            m = b["msg"]
            at = bs + b["pre"] if m.get("at", "voice") == "voice" else bs + float(m["at"])
            sc["msgs"].append((m["who"], m["text"], at))


def prepare(ep):
    scenes = ep["scenes"]
    for sc in scenes:
        for b in sc["beats"]:
            say = b.get("say")
            if say:
                print(f"  {say['who']:6s}: {say['text']}")
                b["wav"] = synth(say["who"], say)
                b["vd"] = len(b["wav"]) / SR
                b["env"] = env(b["wav"], int(b["vd"] * FPS) + 3)

    def layout(f):
        t = 0.0
        for si, sc in enumerate(scenes):
            sc["start"] = t
            lt = 0.0
            for bi, b in enumerate(sc["beats"]):
                pre = b.get("pre", 0.12) * f
                if bi == 0 and sc.get("fade_in", True):
                    pre = max(pre, XF + 0.12)
                post = b.get("pad", 0.22) * f
                fixed = b.get("fixed", False) or sc.get("fixed", False)
                if "vd" in b:
                    d = max(b.get("dur", 0) * (1 if fixed else f), pre + b["vd"] + post)
                else:
                    d = b.get("dur", 1.5) * (1 if fixed else f)
                b["pre"], b["dur"], b["lstart"] = pre, d, lt
                lt += d
            sc["dur"] = lt
            t = sc["start"] + lt - (XF if si + 1 < len(scenes) else 0)
        return scenes[-1]["start"] + scenes[-1]["dur"]

    total = layout(1.0)
    limit = 58.5
    if total > limit:
        lo, hi = 0.45, 1.0
        for _ in range(14):
            mid = (lo + hi) / 2
            if layout(mid) > limit:
                hi = mid
            else:
                lo = mid
        total = layout(lo)
        print(f"  (tightened the pauses to fit {limit}s)")
    for sc in scenes:
        compile_scene(sc)
    return scenes, total


# ----------------------------------------------------------------------------
# FRAME DRAWING
# ----------------------------------------------------------------------------
VOTE_OPTS = {}
VOTE_FOLLOW = "FOLLOW FOR PART 2"
POLL = None


def beat_at(sc, lt):
    i = bisect.bisect_right(sc["lstarts"], lt) - 1
    return sc["beats"][max(0, min(i, len(sc["beats"]) - 1))]


def cam_state(sc, lt):
    cams = sc["cams"]
    i = 0
    for j, c in enumerate(cams):
        if lt >= c[0]:
            i = j
    bs, be, tgt, drift = cams[i]
    if i > 0:
        pb = cams[i - 1]
        prev = (pb[2][0], pb[2][1], pb[2][2] * (1 + pb[3]))
    else:
        prev = tgt
    k = ease((lt - bs) / max(0.05, min(0.85, (be - bs) * 0.85)))
    cx, cy, z = (lerp(prev[j], tgt[j], k) for j in range(3))
    z *= 1 + drift * clamp((lt - bs) / max(0.01, be - bs))
    cx = clamp(cx, W / 2 / z, W - W / 2 / z)
    cy = clamp(cy, H / 2 / z, H - H / 2 / z)
    return cx, cy, z


def char_pos(sc, who, lt):
    c = sc["cast"][who]
    pos = (c["x"], c["y"], c["s"])
    moving, slow = False, False
    for t0, t1, a, b_, sl in sc["segs"][who]:
        if lt >= t1:
            pos = b_
        elif lt > t0:
            u = ease((lt - t0) / max(0.01, t1 - t0))
            pos = tuple(lerp(a[i], b_[i], u) for i in range(3))
            moving, slow = True, sl
            break
        else:
            break
    return pos, moving, slow


def char_expr(sc, who, lt):
    kf = sc["kf"][who]
    i = 0
    for j, k_ in enumerate(kf):
        if lt >= k_[0]:
            i = j
    cur = kf[i]
    prev = kf[i - 1] if i > 0 else cur
    k = ease((lt - cur[0]) / 0.22)
    E = blend_expr(prev[1], cur[1], k)
    look = lerp(prev[2], cur[2], k)
    tilt = lerp(TILT.get(prev[1], 0), TILT.get(cur[1], 0), k)
    return E, look, tilt, cur[1]


def draw_subtitle(cv, b, blt):
    say = b.get("say")
    if not say or b.get("sub") is False or blt < b["pre"]:
        return
    C = CHARS[say["who"]]
    label = C["name"] + (" (thinking)" if say.get("vo") else "")
    k = bounce((blt - b["pre"]) * 7)
    lines = wrap(say["text"], 74, 900)
    cv.save()
    cv.translate(540, 1330)
    cv.scale(0.9 + 0.1 * k, 0.9 + 0.1 * k)
    tw = skia.Font(TF, 40).measureText(label)
    rrect(cv, -tw / 2 - 28, -56, tw / 2 + 28, 6, 30, fill(C["tag"]))
    rrect(cv, -tw / 2 - 28, -56, tw / 2 + 28, 6, 30, stroke(OUT, 5))
    text(cv, label, 0, -8, 40, "#FFFFFF", OUT, 0.14)
    for i, ln in enumerate(lines):
        text(cv, ln, 0, 78 + i * 88, 74, "#FFFFFF", OUT, 0.2)
    cv.restore()


def draw_scene(cv, sc, lt, t):
    b = beat_at(sc, lt)
    blt = lt - b["lstart"]
    cx, cy, z = cam_state(sc, lt)
    img = get_bg(sc["bg"], sc.get("blur", 0))
    cv.save()
    cv.translate(W / 2, H / 2)
    cv.scale(z, z)
    cv.translate(-cx, -cy)
    cv.save()
    cv.scale(1 / BGS, 1 / BGS)
    cv.drawImage(img, 0, 0, LIN)
    cv.restore()

    say = b.get("say")
    speaker = say["who"] if say and not say.get("vo") else None
    heard = say["who"] if say else None
    states = {}
    for who in sc["cast"]:
        (x, y, s), moving, slow = char_pos(sc, who, lt)
        E, look, tilt, ename = char_expr(sc, who, lt)
        states[who] = (x * W, y, s)
        if x < -0.5 or x > 1.5 or y < -900:
            continue
        ph = CHARS[who]["ph"]
        talk = 0.0
        if who == speaker and "env" in b:
            fi = int((blt - b["pre"]) * FPS)
            if 0 <= fi < len(b["env"]):
                talk = float(b["env"][fi])
        nod = -11 * talk
        if heard and who != heard:
            nod += 4 * math.sin(t * 1.7 + ph)
            other = states.get(heard) or None
        boost = clamp((talk - 0.55) * 2.6, 0, 1)
        t_eff = t * (0.45 if slow else 1.0)
        states[who] = (x * W, y, s)
        sc.setdefault("_draw", []).append((y, who, x * W, y, s, E, talk, t_eff, look, tilt, nod, boost, moving))
    for item in sorted(sc.pop("_draw", []), key=lambda i: (i[0], i[1])):
        _, who, x, y, s, E, talk, t_eff, look, tilt, nod, boost, moving = item
        draw_char(cv, who, x, y, s, E, talk, t_eff, look, tilt, nod, boost, moving)

    if sc.get("corner"):
        cv.drawRect(R(-60, 0, 300, H), fill("#2F80FF"))
        cv.drawRect(R(-60, 0, 300, H), stroke(OUT, 8))
        for k in range(8):
            cv.drawLine(40, 260 + k * 18, 230, 260 + k * 18, stroke(OUT, 6, 140))
        cv.drawRect(R(255, 0, 300, H), fill("#1E5FCC"))
    if sc.get("table"):
        prop_table(cv, any(n == "pizza" for n, _ in b.get("props", [])))
    for name, kw in b.get("props", []):
        if name == "ball":
            prop_ball(cv, kw["x"], kw["y"], kw["r"], t)
        if name == "tickets":
            ax, ay, asc = states[kw["anchor"]]
            skin = CHARS[kw["anchor"]]["skin"]
            prop_tickets(cv, ax + kw["dx"] * asc, ay + kw["dy"] * asc, kw["s"] * (asc if asc > 0 else 1) * 1.15,
                         kw.get("shake"), t, skin)
        elif name == "cups":
            prop_cups(cv, kw["x"], kw["y"], kw["s"], lt, kw["spill"])
    cv.restore()

    if b.get("tint"):
        cv.drawRect(R(0, 0, W, H), fill(b["tint"][0], b["tint"][1]))
    for label, x, y, d in b.get("whispers", []):
        prop_whisper(cv, label, x, y, blt, d)
    for label, kw in b.get("pops", []):
        if blt >= kw["t0"]:
            prop_pop(cv, label, kw["x"], kw["y"], kw["size"], kw["color"], blt - kw["t0"])
    if b.get("phone") and sc["phone_t0"] is not None:
        ty = b.get("typing")
        typing = ty[0] if ty and blt < ty[1] * b["dur"] else None
        prop_phone(cv, sc, lt, typing)
    if b.get("poll") and POLL:
        prop_poll(cv, POLL["options"], POLL["votes"], POLL["winner"], blt)
    if b.get("vote"):
        vtime = blt - (b["pre"] + b["vd"] - 0.4)
        prop_vote(cv, VOTE_OPTS, blt, max(0, vtime), VOTE_FOLLOW)
    cv.drawRect(R(0, 0, W, H), radial_paint(W / 2, H / 2, H * 0.78,
                                            [("#000000", 0, 0), ("#000000", 0, 0.55), ("#000000", 110, 1)]))
    draw_subtitle(cv, b, blt)


def srt_time(t):
    ms = int(t * 1000)
    return f"{ms // 3600000:02d}:{ms // 60000 % 60:02d}:{ms // 1000 % 60:02d},{ms % 1000:03d}"


def main():
    global RS, VOTE_OPTS, VOTE_FOLLOW, POLL
    ap = argparse.ArgumentParser()
    ap.add_argument("--episode", type=int, default=1)
    ap.add_argument("--preview", action="store_true", help="small and fast test render")
    ap.add_argument("--stills", action="store_true", help="only save one PNG per beat")
    ap.add_argument("--voices", action="store_true", help="only make voice samples to listen to")
    args = ap.parse_args()
    os.makedirs(WORK, exist_ok=True)
    os.makedirs(OUTDIR, exist_ok=True)
    if args.voices:
        voice_samples()
        return
    if args.episode not in EPISODES:
        sys.exit(f"Episode {args.episode} is not in EPISODES. Add it at the bottom of render_episode.py.")
    if args.preview:
        RS = 0.5
    load_font()
    ep = EPISODES[args.episode]()
    VOTE_OPTS = ep["options"]
    VOTE_FOLLOW = ep.get("follow", "FOLLOW FOR PART 2")
    POLL = ep.get("poll")
    print("Writing the voices...")
    scenes, total = prepare(ep)
    print(f"Episode length: {total:.1f} seconds")
    if total > 60:
        print("WARNING: longer than 60 seconds.")
    elif total < 45:
        print("WARNING: shorter than 45 seconds.")
    w_, h_ = int(W * RS), int(H * RS)
    surf = skia.Surface(w_, h_)
    cv = surf.getCanvas()

    def render(t):
        cv.save()
        cv.scale(RS, RS)
        cv.clear(col("#FFFFFF"))
        active = [sc for sc in scenes if sc["start"] <= t < sc["start"] + sc["dur"]] or [scenes[-1]]
        for sc in active:
            lt = min(t - sc["start"], sc["dur"] - 0.001)
            a = 1.0
            if sc.get("fade_in", True) and lt < XF and sc is not scenes[0]:
                a = ease(lt / XF)
            if a < 1.0:
                pa = skia.Paint()
                pa.setAlphaf(a)
                cv.saveLayer(None, pa)
                draw_scene(cv, sc, lt, t)
                cv.restore()
            else:
                draw_scene(cv, sc, lt, t)
        cv.restore()
        return surf.makeImageSnapshot()

    if args.stills:
        for si, sc in enumerate(scenes):
            for bi, b in enumerate(sc["beats"]):
                t = sc["start"] + b["lstart"] + b["dur"] * 0.7
                render(t).save(os.path.join(OUTDIR, f"still_{si+1}_{bi+1:02d}.png"), skia.kPNG)
        print("Saved stills to", OUTDIR)
        return

    print("Mixing the sound...")
    audio = mix_audio(scenes, total)
    apath = os.path.join(WORK, "audio.wav")
    write_wav(apath, audio)

    nframes = int(total * FPS)
    mp4 = os.path.join(OUTDIR, ep["file"] + ".mp4")
    cmd = ["ffmpeg", "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "bgra", "-s", f"{w_}x{h_}",
           "-r", str(FPS), "-i", "-", "-i", apath, "-map", "0:v", "-map", "1:a",
           "-c:v", "libx264", "-preset", "medium", "-crf", "18", "-pix_fmt", "yuv420p",
           "-movflags", "+faststart", "-c:a", "aac", "-b:a", "192k", "-t", f"{total:.3f}", mp4]
    ff = subprocess.Popen(cmd, stdin=subprocess.PIPE)
    cover_t = 1.0
    for sc in scenes:
        for b in sc["beats"]:
            if b.get("cover"):
                cover_t = sc["start"] + b["lstart"] + b["dur"] * 0.6
    print(f"Drawing {nframes} frames...")
    for fi in range(nframes):
        img = render(fi / FPS)
        arr = img.toarray(colorType=skia.kBGRA_8888_ColorType, alphaType=skia.kUnpremul_AlphaType)
        ff.stdin.write(np.ascontiguousarray(arr).tobytes())
        if fi % 150 == 0:
            print(f"  {fi}/{nframes}")
    ff.stdin.close()
    ff.wait()
    render(cover_t).save(os.path.join(OUTDIR, ep["file"] + "_cover.png"), skia.kPNG)
    with open(os.path.join(OUTDIR, ep["file"] + ".srt"), "w", encoding="utf-8") as f:
        n = 1
        for sc in scenes:
            for b in sc["beats"]:
                if b.get("say") and b.get("sub") is not False:
                    a = sc["start"] + b["lstart"] + b["pre"]
                    f.write(f"{n}\n{srt_time(a)} --> {srt_time(sc['start'] + b['lstart'] + b['dur'])}\n"
                            f"{CHARS[b['say']['who']]['name']}: {b['say']['text']}\n\n")
                    n += 1
    print("DONE ->", mp4)


if __name__ == "__main__":
    main()
