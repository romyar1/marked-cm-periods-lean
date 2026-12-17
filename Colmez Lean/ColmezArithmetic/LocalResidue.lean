import ColmezArithmetic.LocalFixedChain
import ColmezArithmetic.StageColumns
import ColmezArithmetic.SeparationExitLocal
import ColmezArithmetic.SeparationCollision

/-!
# Actual residue labels in the varying CM field

We work in the given marked splitting field, restricting the finite
embedding of the matrix coefficients to that field. At a long mark
the whole residue series descends to the original bottom label, with
no assumption of unramifiedness.
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

/-- Realize each chosen infinite embedding inside the marked splitting field. -/
def label (v : InfinitePlace s.L) : s.L →ₐ[ℚ] M.M :=
  (embedding_lift (ω.comp M.ι) M.ρ (Φ v).toRatAlgHom).choose

omit [IsGalois ℚ K] in
theorem label_spec (v : InfinitePlace s.L) :
    (ω.comp M.ι).comp (s.label M v) = (Φ v).toRatAlgHom :=
  (embedding_lift (ω.comp M.ι) M.ρ (Φ v).toRatAlgHom).choose_spec

abbrev restricted := ι.comp B.φ.toRingHom
abbrev localType := splitType (ω.comp M.ι) (s.field.induce S)

def radius (v : InfinitePlace s.L) : ℝ :=
  residueRadius (s.localType M) (s.label M v) p (s.restricted M B p ι)

def exitsAt (v : InfinitePlace s.L) (l : ℕ) : Prop :=
  (padicPrimeLift p (s.restricted M B p ι)).frob ^ l • s.label M v ∉ s.localType M

def targetAt (v : InfinitePlace s.L) (l : ℕ) : InfinitePlace s.L :=
  InfinitePlace.mk ((ω.comp M.ι).comp
    ((padicPrimeLift p (s.restricted M B p ι)).frob ^ l • s.label M v)).toRingHom

omit [IsGalois ℚ K] in
theorem label_square {v : InfinitePlace s.L} (hv : v ∈ s.long) :
    (s.label M v).comp s.field.incl = M.incl.comp τ := by
  have h := (Set.mem_toFinset.mp hv).1
  apply AlgHom.ext
  intro y
  apply (ω.comp M.ι).injective
  let := a.t
  have he : Φ v (s.field.incl y) = Φ s.w (s.field.incl y) :=
    RingHom.congr_fun h (a.data.embedding y)
  exact (AlgHom.congr_fun (s.label_spec M v) (s.field.incl y)).trans
    (he.trans ((AlgHom.congr_fun s.field.restriction y).trans
      (congrArg ω (AlgHom.congr_fun M.compatible.symm (τ y)))))

theorem long_residue {v : InfinitePlace s.L} (hv : v ∈ s.long) (l : ℕ) :
    residueExit (s.localType M) (s.label M v) p (s.restricted M B p ι) l =
      s.fraction M B p ι l := by
  refine (residueExit_induce s.field S (ω.comp M.ι) (s.label M v) p
    (s.restricted M B p ι) l).trans ?_
  refine (congrArg (fun γ : E →ₐ[ℚ] M.M => residueExit (splitType (ω.comp M.ι) S)
    γ p (s.restricted M B p ι) l) (s.label_square M hv)).trans ?_
  refine (residueExit_restrict M.incl (ω.comp M.ι) S τ p (s.restricted M B p ι) l).trans ?_
  have he : (ω.comp M.ι).comp M.incl = ω.comp j := congrArg ω.comp M.compatible
  rw [he]
  rfl

omit [IsGalois ℚ K] in
theorem fraction_nonneg (l : ℕ) : 0 ≤ s.fraction M B p ι l := by
  unfold fraction localFraction residueExit
  positivity

theorem long_radius {v : InfinitePlace s.L} (hv : v ∈ s.long) :
    localExit p (Y x) (s.fraction M B p ι) ≤ 1 / (p.val - 1 : ℝ) - s.radius M B p ι v := by
  have hs := residueExit_hasSum (s.localType M) (s.label M v) p (s.restricted M B p ι)
  simp_rw [s.long_residue M B p ι hv] at hs
  exact Local.exit_le_of_sum (Y_pos x) (s.fraction_nonneg M B p ι) hs

omit [IsGalois ℚ K] in
theorem radius_le (v : InfinitePlace s.L) : s.radius M B p ι v ≤ 1 / (p.val - 1 : ℝ) := by
  apply sub_nonneg.mp
  have hs := residueExit_hasSum (s.localType M) (s.label M v) p (s.restricted M B p ι)
  rw [radius, ← hs.tsum_eq]
  apply tsum_nonneg
  intro n
  unfold residueExit
  positivity

omit [IsGalois ℚ K] in
theorem test_good (hp : ¬p.val ∣ a.Q) (v : InfinitePlace s.L) (l : ℕ) :
    residueExit (s.localType M) (s.label M v) p (s.restricted M B p ι) l =
      if s.exitsAt M B p ι v l then 1 else 0 := by
  rw [localType, s.good_exit _ _ p _ l hp]
  unfold exitsAt localType
  split_ifs <;> rfl

theorem fraction_good (hp : ¬p.val ∣ a.Q) :
    s.fraction M B p ι = fun l => if s.exitsAt M B p ι s.w l then 1 else 0 := by
  have hw : s.w ∈ s.long := by simp [long]
  funext l
  exact (s.long_residue M B p ι hw l).symm.trans (s.test_good M B p ι hp s.w l)

end Colmez.ChosenBottom.Stage
