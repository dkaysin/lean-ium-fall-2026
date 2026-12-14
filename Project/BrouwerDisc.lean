import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Теорема Брауэра о неподвижной точке для круга

Всякое непрерывное отображение замкнутого круга `D = {z : ‖z‖ ≤ 1} ⊆ ℂ` в себя
имеет неподвижную точку.

### Идея доказательства.

Если $f(x) \ne x$ для всех $x \in D$,
то луч из $f(x)$ через $x$ пересекает окружность $S^1$ в точке $r(x)$.
Отображение $r : D \to S^1$ непрерывно и тождественно на $S^1$,
то есть $S^1$ -- ретракт $D$.
Ретракт односвязного пространства односвязен.
Круг выпуклый, поэтому односвязен, но окружность не односвязна.

### Предварительный план

1. Круг `D` односвязен.
2. Окружность не односвязна.
3. Ретракт непустого односвязного пространства односвязен.
4. Не существует ретракции `D → S¹`.
5. Если `f : D → D` не имеет неподвижных точек, то формула луча задает ретракцию `D → S¹`.
6. Теорема Брауэра.

### Что есть в Mathlib

- `AddCircle`
- `Path`
- `SimplyConnectedSpace`
- `Convex.contractibleSpace`

NB! в v4.35 Mathlib'а добавили ряд полезных лемм про фундаментальную группу окружности:
- Topology/Covering/FundamentalGroupCircle.lean
- Topology/Homotopy/Lifting.lean
Из них будет проще вывести, например, что окружность не односвязна.
Текущий проект фиксирует v4.34.
-/


-- ## 0. Определения

def D : Set ℂ := {z | ‖z‖ ≤ 1}

-- В качестве окружности `S¹` используем `Circle` из Mathlib

-- Вложение окружности в круг
def circleToD : C(Circle, D) where
  toFun z := ⟨z, (Circle.norm_coe z).le⟩
  continuous_toFun := by fun_prop

-- Ретракция вдоль вложения `i : A → X`: непрерывное `r : X → A` с `r ∘ i = id`
structure Retraction {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (i : C(A, X)) where
  r : C(X, A)
  retract : r ∘ i = ContinuousMap.id A

-- ## 1. Круг `D` односвязен

instance D_simplyConnected : SimplyConnectedSpace D := by
  sorry

-- ## 2. Окружность не односвязна

-- [TODO]

-- ## 3. Ретракт односвязного пространства односвязен

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

-- ретракт односвязного пространства односвязен
theorem Retraction.simplyConnectedSpace [SimplyConnectedSpace X] {i : C(A, X)}
    (ρ : Retraction i) : SimplyConnectedSpace A := by
  sorry

-- ## 4. Не существует ретракции `D → S¹`

-- Не существует ретракции `D → S¹` вдоль `circleToD`
theorem no_nonempty_retraction : ¬ Nonempty (Retraction circleToD) := by
  sorry

-- ## 5. Отображение без неподвижных точек задает ретракцию `D → S¹`

-- Ретракция `x ↦ ray f x` круга на окружность (вдоль `circle_i`)
noncomputable def retractionOfNoFixedPoint (f : C(D, D)) (hf : ∀ x, f x ≠ x) :
    Retraction circleToD where
  r := by sorry
  retract := by sorry

-- ## 6. Теорема

-- от противного: пусть у `f` нет неподвижных точек
-- тогда формула луча задает ретракцию `D → S¹`
-- но такой ретракции не существует
theorem brouwer_disc (f : C(D, D)) : ∃x, f x = x := by
  by_contra h
  rw [not_exists] at h
  have r : Retraction circleToD := retractionOfNoFixedPoint f h
  have ner : Nonempty (Retraction circleToD) := Nonempty.intro r
  exact no_nonempty_retraction ner
