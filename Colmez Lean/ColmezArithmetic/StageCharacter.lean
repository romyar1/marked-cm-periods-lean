import ColmezArithmetic.StageRamified
import ColmezArithmetic.TerminalCovariance
import ColmezArithmetic.TerminalSize

/-!
# Unramified terminal characters on the actual rows

Both members of a conjugate pair over the terminal prime avoid the
auxiliary modulus. The exact characters of the marked tower therefore
have trivial determinant factor on the integral subgroup.
-/
noncomputable section
open New New.Space New.IsSplitLevel NumberField SharedLean.CM Matrix
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales Terminal
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] [Fact l.N.Prime] (ι : ℂ ≃+* PadicAlgCl l.N)

def liftCharacter (r : ℕ) : HeckeChar s.L :=
  ((s.characters hx l hc).u.μ (o a.Q x) (R x ^ 8) r).baseChange

theorem weight_unramified (r : ℕ) (w : FinPlace s.L) (hw : w ∈ weightPlaces s.L ι) :
    CharUnramifiedAt (s.liftCharacter hx l hc r).finPart w := by
  let C := s.characters hx l hc
  have off (v : FinPlace s.L) (hv : (l.N : 𝓞 s.L) ∈ v.asIdeal) : v ∉ C.𝔪.places := by
    change ¬ C.𝔪.ideal ≤ v.asIdeal
    rw [C.ideal,Ideal.span_singleton_le_iff_mem]
    exact s.aux_away_terminal l _ (s.branch hx l hc).aux_norm v hv
  have hp := weight_mem ι hw
  exact (C.u.μ_weight (o a.Q x) (R x ^ 8) r).charUnramifiedAt
    (C.u.off_pow r w (off _ hp))
    (C.u.off_pow r (star w) (off _ (by simpa [mem_star_place] using hp)))

variable {X : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    (i : ∀ r, X r ⊕ Unit ≃ Rows x r) (g : ∀ r, Gf s.L (Rows x r))
    [Λ : IsSplitLevel (weightPlaces s.L ι) l.N]

abbrev rowRep (r : ℕ) : Rep ℂ (GL (X r ⊕ Unit) (LocProd (weightPlaces s.L ι))) :=
  formRep (i r) (g r) (s.diagram hx).input ((s.diagram hx).sourceTwist r) (weightPlaces s.L ι)

def commutation (X : ℕ → Type) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] (r : ℕ) : ℂ :=
  edgeRatio (s.liftCharacter hx l hc (r + 1)) (X r) (X (r + 1)) (weightPlaces s.L ι)

include i in
theorem commutation_norm (r : ℕ) : ‖ι (s.commutation hx l hc ι X r)‖ ≤ 1 := by
  have hr := Fintype.card_congr (i r)
  have hs := Fintype.card_congr (i (r + 1))
  simp only [Rows,Fintype.card_fin,Fintype.card_sum,Fintype.card_unit] at hr hs
  apply edgeRatio_norm _ ι.toRingHom
  rw [Nat.succ_mul] at hs
  omega

end Colmez.ChosenBottom.Stage
