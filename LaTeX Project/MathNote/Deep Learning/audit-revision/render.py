import sys, pymupdf
PDF = '/mnt/d/Data/Mathematics Materials/深度学习 基础与概念 ([英] 克里斯托弗・毕晓普, [英] 休・毕晓普 著, 邹欣, 阮思捷, 刘志毅, 王树良 译) (Z-Library).pdf'
doc = pymupdf.open(PDF)
for p in [int(x) for x in sys.argv[1:]]:
    page = doc[p - 1]
    print(p, page.rect, page.rotation, page.get_text('text')[:200].replace('\n', ' | '))
    pix = page.get_pixmap(dpi=150)
    pix.save(f'/tmp/dlpages/render_p{p}.png')
