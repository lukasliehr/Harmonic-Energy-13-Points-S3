#!/usr/bin/env python3
"""Writes square-grid-on-torus.svg: the minimizer for 13 points on the three-sphere.

    python3 Visualization/make_svg.py

The picture is an animated SVG without scripts. The configuration `C*` of the theorem consists of the points x_j = (w^j, w^{5j})/√2 with
w = e^{2πi/13}. They lie on the torus |z| = |w|. The picture shows this torus as a torus of revolution: the phase of the first coordinate is
the angle about the vertical axis and the phase of the second one is the angle around the tube. So the angles are true, the distances are not.
The lines join the 26 pairs x_j, x_{j+2} and x_j, x_{j+3}, the pairs with the largest inner product. In units of 2π/13 the two steps are (2,-3)
and (3,2). These vectors are orthogonal and have the same length, so the lines form a square grid with 13 squares on the torus with its flat
metric; the small picture on the right shows the torus cut open. The animation is the motion of the grid along its lines until every point
has reached the next one, x_j -> x_{j+3}. It comes from a one-parameter group of rotations of the sphere. The program uses the standard library
of Python only.
"""
import math
import os

# ---- the configuration ----------------------------------------------------------------------------
N = 13
H = 2 * math.pi / N
X = [tuple(math.sqrt(0.5) * v for v in (math.cos(H * j), math.sin(H * j), math.cos(5 * H * j), math.sin(5 * H * j))) for j in range(N)]
ENERGY = sum(1 / math.dist(X[i], X[j]) ** 2 for i in range(N) for j in range(i))
assert abs(ENERGY - 208 / 5) < 1e-12
STEPS_OF_GRID = [(2, 2, -3), (3, 3, 2)]  # difference of the indices, and the step in units of 2π/13; 5*2 = -3 and 5*3 = 2 modulo 13
assert all((5 * d - b) % N == 0 and d == a for d, a, b in STEPS_OF_GRID)
INNER = [[sum(p * q for p, q in zip(X[0], X[d]))] for d in range(N)]
assert sorted(d for d in range(1, N) if INNER[d][0] > 0.3) == [2, 3, 10, 11]

# ---- the picture ----------------------------------------------------------------------------------
W, HEIGHT = 840, 440
CX, CY = 226, 204                        # the place of the centre of the torus in the picture
UNIT = 80.0                              # the length of a unit in the picture
RING, TUBE = 1.55, 0.7                   # the radii of the torus
ELEV = math.radians(40)                  # the elevation of the camera
STEPS = 20                               # stored positions of the motion
PIECES = 10                              # a line is drawn as a polygon with this number of sides
SHIFT = math.radians(20)                 # the angle around the tube of the phase 0
BALL = 7.6                               # the radius of a point in the picture
DUR = 14                                 # the time in which a point reaches the next one, in seconds
PAGE, INK, INK2, MUTED, HAZE = "#f9f9f7", "#0b0b0b", "#52514e", "#6f6e69", "#e3e5e9"
BLUE, GREEN = "#2a78d6", "#149a6b"
TIMES = [k / STEPS for k in range(STEPS + 1)]


def place(a, b):
    """The place in the picture of the point of the torus with the phases a, b, and the cosine of the angle between the normal of the torus and
    the direction to the camera (positive: the front of the torus)."""
    b += SHIFT
    r, height = RING + TUBE * math.cos(b), TUBE * math.sin(b)
    right, depth = r * math.cos(a), r * math.sin(a)
    front = math.cos(b) * math.sin(a) * math.cos(ELEV) + math.sin(b) * math.sin(ELEV)
    return CX + UNIT * right, CY - UNIT * (height * math.cos(ELEV) - depth * math.sin(ELEV)), front


def point(j, s, step, time):
    """The point x_j, moved by s times a step of the grid, at a time of the motion."""
    return place(H * (j + step[1] * s + 3 * time), H * (5 * j + step[2] * s + 2 * time))


def num(x, digits=1):
    s = f"{x:.{digits}f}"
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return "0" if s in ("-0", "") else s


def mix(color, other, t):
    a, b = ([int(c[i:i + 2], 16) for i in (1, 3, 5)] for c in (color, other))
    return "#" + "".join(f"{round(x + (y - x) * t):02x}" for x, y in zip(a, b))


def animation(tag, attr, values, extra=""):
    return f'<{tag} attributeName="{attr}"{extra} dur="{DUR}s" repeatCount="indefinite" values="{";".join(values)}"/>'


def line(j, step, color):
    """The line from x_j along a step of the grid; its colour fades on the far side."""
    ds, colors, widths = [], [], []
    for t in TIMES:
        q = [point(j, k / PIECES, step, t) for k in range(PIECES + 1)]
        ds.append("M" + "L".join(f"{num(x)} {num(y)}" for x, y, _ in q))
        d = q[PIECES // 2][2]
        colors.append(mix(color, HAZE, min(0.88, max(0.08, 0.5 - 0.75 * d))))
        widths.append(num(2.1 + 0.8 * d, 2))
    return (f'<path d="{ds[0]}" stroke="{colors[0]}" stroke-width="{widths[0]}">' + animation("animate", "d", ds)
            + animation("animate", "stroke", colors) + animation("animate", "stroke-width", widths) + "</path>")


def ball(q, g):
    """A moving point: a pale copy, and over it a copy in full colour that fades on the far side."""
    pos = [f"{num(x)} {num(y)}" for x, y, _ in q]
    rad = [num(BALL * (1 + 0.1 * d), 2) for _, _, d in q]
    near = [num(min(1.0, max(0.0, 0.5 + 1.1 * d)), 2) for _, _, d in q]
    r = animation("animate", "r", rad)
    return (f'<g transform="translate({pos[0]})">' + animation("animateTransform", "transform", pos, ' type="translate"')
            + f'<circle r="{rad[0]}" fill="url(#{g}f)">{r}</circle><circle r="{rad[0]}" fill="url(#{g})" opacity="{near[0]}">{r}'
            + animation("animate", "opacity", near) + "</circle></g>")


def gradient(name, color, haze=0.0):
    stops = [(0, mix(color, "#ffffff", 0.62)), (.45, color), (1, mix(color, "#000000", 0.38))]
    return (f'<radialGradient id="{name}" cx=".34" cy=".3" r=".8">'
            + "".join(f'<stop offset="{num(o, 2)}" stop-color="{mix(c, HAZE, haze)}"/>' for o, c in stops) + "</radialGradient>")


TX = 462                                 # the left edge of the text
SX, SY, SIDE = TX, 132, 130              # the torus cut open


def cut_open():
    """The square of the two phases with the points and the grid lines; opposite sides are identified."""
    u = SIDE / N
    r = [f'<rect x="{SX}" y="{SY}" width="{SIDE}" height="{SIDE}" fill="#eef0f3"/><g clip-path="url(#sq)" fill="none" stroke-width="1.5" stroke-linecap="round">']
    for (_, a, b), color in zip(STEPS_OF_GRID, (INK2, INK2)):
        for j in range(N):
            for p in (-1, 0, 1):
                for q in (-1, 0, 1):
                    x, y = SX + u * (j + 0.5 + N * p), SY + SIDE - u * ((5 * j) % N + 0.5 + N * q)
                    if -4 * u < x - SX < SIDE + 4 * u and -4 * u < y - SY < SIDE + 4 * u:
                        r.append(f'<path d="M{num(x)} {num(y)}l{num(a * u)} {num(-b * u)}" stroke="{color}" stroke-opacity=".75"/>')
    r.append("</g>")
    r += [f'<circle cx="{num(SX + u * (j + 0.5))}" cy="{num(SY + SIDE - u * ((5 * j) % N + 0.5))}" r="4.4" fill="url(#b)"/>' for j in range(N)]
    r.append(f'<rect x="{SX}" y="{SY}" width="{SIDE}" height="{SIDE}" fill="none" stroke="{INK}" stroke-opacity=".22"/>')
    return "".join(r)


def check_loop():
    """At the end of the motion x_j stands where x_{j+3} stood at the beginning, and so do the lines."""
    for j in range(N):
        for step in STEPS_OF_GRID:
            for s in (0, 0.3, 1):
                assert all(abs(x - y) < 1e-9 for x, y in zip(point(j, s, step, 1), point(j + 3, s, step, 0)))


def svg():
    font = "Inter,system-ui,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif"
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {HEIGHT}" width="{W}" height="{HEIGHT}" font-family="{font}" role="img" aria-labelledby="t d">',
        '<title id="t">The minimizer for 13 points on the three-sphere: a square grid on a torus</title>',
        '<desc id="d">Thirteen points on the unit sphere of four-dimensional space. They lie on the torus between two orthogonal great circles and form a '
        'square grid with thirteen squares on it. The torus is drawn as a torus of revolution, and the grid moves along its lines. '
        f'The harmonic energy 208/5 = {ENERGY:.1f} of this configuration is the minimum for 13 points.</desc>',
        "<defs>", gradient("b", BLUE), gradient("bf", BLUE, 0.55),
        f'<clipPath id="sq"><rect x="{SX}" y="{SY}" width="{SIDE}" height="{SIDE}"/></clipPath>',
        '<radialGradient id="shadow"><stop offset="0" stop-color="#141a2a" stop-opacity=".17"/><stop offset=".6" stop-color="#141a2a" stop-opacity=".05"/>'
        '<stop offset="1" stop-color="#141a2a" stop-opacity="0"/></radialGradient>', "</defs>",
        f'<rect x=".5" y=".5" width="{W - 1}" height="{HEIGHT - 1}" rx="14" fill="{PAGE}" stroke="{INK}" stroke-opacity=".1"/>',
        f'<ellipse cx="{CX}" cy="396" rx="150" ry="11" fill="url(#shadow)"/>',
        # the torus: in a projection without perspective its picture is the ellipse of the middle circle of the tube, thickened by the radius of the tube
        *(f'<ellipse cx="{CX}" cy="{CY}" rx="{num(UNIT * RING)}" ry="{num(UNIT * RING * math.sin(ELEV))}" fill="none" stroke="{c}" stroke-width="{num(2 * UNIT * TUBE * q)}"/>'
          for q, c in ((1.0, "#e4e7ec"), (0.86, "#e9ebef"), (0.7, "#eef0f3"), (0.5, "#f3f4f6"), (0.28, "#f7f8f9"))),
        '<g fill="none" stroke-linecap="round" stroke-linejoin="round">', *(line(j, step, INK2) for step in STEPS_OF_GRID for j in range(N)), "</g>",
        *(ball([point(j, 0, STEPS_OF_GRID[0], t) for t in TIMES], "b") for j in range(N)),
        f'<text x="{TX}" y="50" font-size="13" fill="{MUTED}">Harmonic energy of 13 points on S³</text>',
        f'<text font-size="23" font-weight="600" fill="{INK}" letter-spacing="-.35"><tspan x="{TX}" y="80">A square grid with thirteen</tspan>'
        f'<tspan x="{TX}" y="108">squares on a torus</tspan></text>',
        cut_open(),
        f'<text font-size="14" fill="{INK2}"><tspan x="{SX + SIDE + 22}" y="156">The torus cut open: opposite</tspan>'
        f'<tspan x="{SX + SIDE + 22}" y="175">sides belong together</tspan></text>',
        f'<text font-size="12.5" fill="{MUTED}"><tspan x="{SX + SIDE + 22}" y="203">The points are the multiples of</tspan>'
        f'<tspan x="{SX + SIDE + 22}" y="220">one point in a group of order 13.</tspan>'
        f'<tspan x="{SX + SIDE + 22}" y="237">The lines join the 26 pairs of</tspan><tspan x="{SX + SIDE + 22}" y="254">nearest points.</tspan></text>',
        f'<text font-size="12.5" fill="{MUTED}"><tspan x="{TX}" y="290">Left: the torus drawn as a torus of revolution. The</tspan>'
        f'<tspan x="{TX}" y="307">grid moves along its lines by rotations of the sphere.</tspan></text>',
        f'<line x1="{TX}" y1="330" x2="{W - 44}" y2="330" stroke="{INK}" stroke-opacity=".1"/>',
        f'<text x="{TX}" y="358" font-size="12" fill="{MUTED}">Minimal harmonic energy</text>',
        f'<text x="{TX}" y="392" font-size="27" font-weight="600" fill="{INK}" letter-spacing="-.5">208/5 = 41.6</text>', "</svg>"]
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "square-grid-on-torus.svg")
    check_loop()
    text = svg()
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)
    print(path, len(text.encode()), "bytes")
