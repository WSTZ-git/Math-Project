import pymupdf
PDF = '/mnt/d/Data/Mathematics Materials/深度学习 基础与概念 ([英] 克里斯托弗・毕晓普, [英] 休・毕晓普 著, 邹欣, 阮思捷, 刘志毅, 王树良 译) (Z-Library).pdf'
doc = pymupdf.open(PDF)
for pno in (451, 452, 453):
    page = doc[pno - 1]
    print(f'===== p{pno} rot={page.rotation} =====')
    print(page.get_text('text', sort=True))
