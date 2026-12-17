import ColmezArithmetic.SeesawSupport

/-!
# The analytic data of the lower row

We retain the actual adelic spaces, gradings, Schwartz functions and
splitting characters. The arithmetic parameters of the lattice frames
are used separately to prove boundedness of the relevant orbits.
The recursion uses Axiom Math's `Grading.unfoldStep` at every stage.
-/

noncomputable section

open New New.Grading New.Space Function MeasureTheory

namespace Colmez.Seesaw

/-- The part of a row needed for the successive Bessel integrals. -/
structure AnalyticRow (E : Type) [Field E] [CMType E] [WeilData E] where
  len : ℕ
  N : E
  Y : ℕ → Type
  X : ℕ → Type
  [fintypeY : ∀ i, Fintype (Y i)]
  [decEqY : ∀ i, DecidableEq (Y i)]
  [fintypeX : ∀ i, Fintype (X i)]
  [decEqX : ∀ i, DecidableEq (X i)]
  signs : ∀ i, Y i → ℤˣ
  space : ∀ i, Space E (Y i) (signs i)
  grading : ∀ i, i ≤ len → Grading (space i) N (X i ⊕ Unit) (len-i)
  char : ℕ → ∀ n : Type, [Fintype n] → AutChar E
  datum : ∀ i, 𝒮 ((space i).hom (space (i+1)))
  genericConst_eq : ∀ i (hi : i+1 ≤ len),
    (grading (i+1) hi).genericConst = (grading i (Nat.le_of_succ_le hi)).genericConst
  source : (grading 0 (Nat.zero_le _)).besselGroup → ℂ

attribute [instance] AnalyticRow.fintypeY AnalyticRow.decEqY
  AnalyticRow.fintypeX AnalyticRow.decEqX

variable {E : Type} [Field E] [CMType E] [WeilData E] (R : AnalyticRow E)

namespace AnalyticRow

variable (ξ : ∀ i, GInf E (R.signs i)) (y : ∀ i, Gf E (R.Y i))

/-- Translate the datum at the current outer point only. -/
def movedDatum (i : ℕ) : 𝒮 ((R.space i).hom (R.space (i+1))) :=
  twistedPairWeil (R.char i) ((ξ i, y i), 1) (R.datum i)

/-- Incoming equivariant coefficient at the indicated Bessel group. -/
def unfoldStageOn : ∀ i (hi : i ≤ R.len), (R.grading i hi).besselGroup → ℂ
  | 0, _ => R.source
  | i+1, hi => fun γ ↦
    (R.grading i (by omega)).unfoldStep (R.grading (i+1) hi) (R.char i)
      (R.movedDatum ξ y i) (unfoldStageOn i (by omega)) (γ.val * (ξ (i+1), y (i+1)))

/-- The period before restriction to the next Bessel orbit. -/
def unfoldStage (i : ℕ) (hi : i ≤ R.len) {X : Type} [DecidableEq X] {s : ℕ}
    (Y' : Grading (R.space (i+1)) R.N X s) : G E (R.signs (i+1)) → ℂ :=
  (R.grading i hi).unfoldStep Y' (R.char i) (R.movedDatum ξ y i) (R.unfoldStageOn ξ y i hi)

/-- The geometric input, imposed only on positive intermediate stages.
The first finite point must be integral. All others are arbitrary. -/
def Bounded : Prop :=
  ∀ (u : ∀ j, GInf E (R.signs j)) (v : ∀ j, Gf E (R.Y j)),
    v 0 ∈ stdLevel E (R.Y 0) → ∀ (i : ℕ) (hi : i+1 ≤ R.len) (g : G E (R.signs (i+1))),
      R.unfoldStage u v i (by omega) (R.grading (i+1) hi) g ≠ 0 →
        (R.grading (i+1) hi).HasBoundedOrbit 1 (i+1) g.2

end AnalyticRow

/-- Keep all the data of the row, varying the initial coefficient only. -/
abbrev withSource (W : (R.grading 0 (Nat.zero_le _)).besselGroup → ℂ) : AnalyticRow E :=
  { R with source := W }

/-- The character law propagates through every step, including at
unrestricted outer points. -/
theorem row_equivariant (ξ : ∀ j, GInf E (R.signs j)) (y : ∀ j, Gf E (R.Y j))
    (hW : (R.grading 0 (Nat.zero_le _)).IsEquivariant R.source)
    (k : ℕ) (hk : k ≤ R.len) :
    (R.grading k hk).IsEquivariant (R.unfoldStageOn ξ y k hk) := by
  induction k with
  | zero => exact hW
  | succ k ih =>
    exact isEquivariant_unfoldStep (ih (by omega)) (R.genericConst_eq k hk) (ξ (k+1), y (k+1))

variable (ξ : ∀ j, GInf E (R.signs j)) (y : ∀ j, Gf E (R.Y j))

/-- The normalized integral against the current test, with all preceding
outer variables left free. -/
def rowPeriod (k : ℕ) (hk : k ≤ R.len) (z : G E (R.signs k) → ℂ) : ℂ :=
  ∫ r : (R.grading k hk).besselGroup, R.unfoldStageOn ξ y k hk r *
    z (r.val * (ξ k, y k)) ∂(R.grading k hk).besselMeasure

/-- A single transposed lift, including its normalization. -/
def IsTransposeStep (k : ℕ) (I : ℂ) (z : G E (R.signs k) → ℂ)
    (z' : G E (R.signs (k+1)) → ℂ) : Prop :=
  ∀ g, z g = I * ∫ h, θ ((R.space k).hom (R.space (k+1)))
    (twistedPairWeil (R.char k) (g, h) (R.datum k)) * z' h ∂(R.space (k+1)).quotMeasure

/-- The outgoing grading is separate so this covers the last lift, which
is outside the row for the support argument. -/
theorem row_one_step (hW : (R.grading 0 (Nat.zero_le _)).IsEquivariant R.source)
    (k : ℕ) (hk : k ≤ R.len) {X : Type} [Fintype X] [DecidableEq X]
    (Y' : Grading (R.space (k+1)) R.N X (R.len - (k+1))) (I : ℂ)
    {z : G E (R.signs k) → ℂ} {z' : G E (R.signs (k+1)) → ℂ}
    (htr : IsTransposeStep R k I z z') (hz : (R.space (k+1)).IsAutomorphic z')
    (hrapid : (R.space (k+1)).IsRapid z') :
    Integrable (fun g ↦ R.unfoldStage ξ y k hk Y' g * z' g) Y'.ratBessel.quotMeasure ∧
      rowPeriod R ξ y k hk z =
        I * ∫ g, R.unfoldStage ξ y k hk Y' g * z' g ∂Y'.ratBessel.quotMeasure := by
  obtain ⟨hint, heq⟩ := unfold_translated (R.grading k hk) Y' (R.char k) (R.datum k)
    (ξ k, y k) I (row_equivariant R ξ y hW k hk) hz hrapid
  refine ⟨hint, Eq.trans ?_ heq⟩
  unfold rowPeriod
  exact integral_congr_ae (Filter.Eventually.of_forall fun r ↦ congrArg (_ * ·) (htr _))

end Colmez.Seesaw
