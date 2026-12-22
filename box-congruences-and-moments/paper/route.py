"""Render the reading guide used on page 2. Run in this directory."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab

fonts = Path(reportlab.__file__).resolve().parent / "fonts"
pdfmetrics.registerFont(TTFont("Vera", str(fonts / "Vera.ttf")))
pdfmetrics.registerFont(TTFont("VeraBd", str(fonts / "VeraBd.ttf")))

c = Canvas(str(Path(__file__).with_name("route.pdf")), pagesize=(510, 175), invariant=True, initialFontName="Vera")
c.setTitle("Dependencies of the counting and moment estimates")
navy, teal, quiet = map(HexColor, ["#192F49", "#00665E", "#50637A"])
def box(x, y, w, title, sub, dark=False):
    c.setFillColor(navy if dark else HexColor("#ECF3F3"))
    c.roundRect(x, y, w, 42, 3, stroke=0, fill=1)
    c.setFillColor(HexColor("#FFFFFF") if dark else navy)
    c.setFont("VeraBd", 9.2)
    c.drawCentredString(x+w/2, y+24, title)
    c.setFillColor(HexColor("#C6E4E1") if dark else quiet)
    c.setFont("Vera", 8.6)
    c.drawCentredString(x+w/2, y+10, sub)
def arrow(x,y,u,v):
    c.setLineWidth(1.2)
    c.setStrokeColor(teal)
    c.line(x,y,u,v)
    c.line(u,v,u-4,v+4)
    c.line(u,v,u+4,v+4)
box(0,130,248,"Interpolation on test curves","Products, clusters and successive poles")
box(262,130,248,"Truncated height inequality (V)","Integral points and the diagonal blowup")
box(71,66,368,"Counting sites on a power of the family","Choose one tuple outside all fixed exceptions",True)
arrow(124,130,124,109)
arrow(386,130,386,109)
box(0,2,166,"Polynomial paths","Systems and products")
box(172,2,166,"Partial coefficients","Fourier sums and conductors")
box(344,2,166,"Integral curve patches","Joint collisions and triangles")
for x in [83,255,427]:
    arrow(x,66,x,45)
c.showPage()
c.save()
