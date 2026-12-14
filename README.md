# Формальная верификация в математике

Форк репозитория одноимённого [курса в НМУ](https://mccme.ru/ru/nmu/courses-of-nmu/osen-20262027/nmu_autumn2026_formal_verification/) осеннего семестра 2026-го года.

## Решения задач

Решения заданий добавлены непосредственно в файлы семинаров:

| # | Topic | File | Done | Sorry |
|---|-------|------|------|-------|
| 1 | Terms, types, functions and definitions | [sem01.lean](Seminars/sem01.lean) | 5/5* | 1* |
| 2 | Propositions as types | [sem02.lean](Seminars/sem02.lean) | 21/21 | 0 |
| 3 | Quantifiers, tactics | [sem03.lean](Seminars/sem03.lean) | 3/5 | 2 |
| 4 | Inductive types | [sem04.lean](Seminars/sem04.lean) | 4/5 | 1 |
| 5 | Propositional equality | [sem05.lean](Seminars/sem05.lean) | 4/5 | 1 |
| 6 | Typeclasses | [sem06.lean](Seminars/sem06.lean) | — | — |
| 7 | Axioms and computation. Quotients | [sem07.lean](Seminars/sem07.lean) | 9/10 | 1 |
| 8 | Mathlib: filters and limits | [sem08.lean](Seminars/sem08.lean) | 2/3 | 1 |
| 9 | Mathlib: additive and multiplicative APIs. Morphisms | [sem09.lean](Seminars/sem09.lean) | 1/5 | 4 |
| 10 | Linear maps on generators and bases | [sem10.lean](Seminars/sem10.lean) | 0/3 | 3 |
| | **Total** | | **49/62** | **13** |

Выполнено: **49 из 62 (79%)**.

\* `ex5` в `sem01.lean` не может быть определен -- см. комментарий в файле.


## Проект по формализации

### Тема проекта

Файл проекта: [BrouwerDisc.lean](Project/BrouwerDisc.lean).

Теорема Брауэра о неподвижной точке для диска.

Всякое непрерывное отображение замкнутого диска
$D = \{z \in \mathbb C : |z| \le 1\}$ в себя имеет неподвижную точку.

Идея доказательства.
Если $f(x) \ne x$ для всех $x \in D$,
то луч из $f(x)$ через $x$ пересекает окружность $S^1$ в точке $r(x)$.
Отображение $r : D \to S^1$ непрерывно и тождественно на $S^1$,
то есть $S^1$ -- ретракт $D$.
Ретракт односвязного пространства односвязен.
Диск выпуклый, поэтому односвязен,
но окружность не односвязна -- ее фундаментальная группа $\mathbb Z$.

План:
1. Диск $D$ односвязен.
2. Окружность не односвязна.
3. Ретракт непустого односвязного пространства односвязен.
4. Не существует ретракции $D \to S^1$.
5. Если $f : D \to D$ не имеет неподвижных точек, то формула луча задает ретракцию $D \to S^1$.
6. Теорема Брауэра.

### Комментарии и выводы

[TODO]
