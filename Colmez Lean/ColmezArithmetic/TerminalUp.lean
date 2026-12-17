import ColmezArithmetic.TerminalProjection

/-!
# Preservation of the marked level under the local operator

The factorization into the part at the terminal prime and its complement
adapts Axiom Math, New/UpperBound/Divisibility/SetupAtLevel.lean, lines
382–426, revision c578e9b1, Apache 2.0. We allow an arbitrary row set.
-/
noncomputable section
open Matrix Finset Valued WithZero New New.IsSplitLevel New.Gf New.Space NumberField
namespace Colmez.Terminal
variable {E n R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {P S : Finset (FinPlace E)} {N : ℕ}
    [Fact N.Prime] [hP : IsSplitLevel P N] [hS : IsSplitLevel S N]
    (i : n ⊕ Unit ≃ R) {K : Subgroup (Gf E R)}

omit [Fact N.Prime] in
theorem project_away (g k : Gf E R) :
    (localPoint i g (project (P := P) i g k))⁻¹ * k ∈ trivialOn R P := by
  let b := (localPoint i g (project (P := P) i g k))⁻¹ * k
  have h_one : atPlaces P b = 1 := by
    change atPlaces P ((g * hP.terminalEmbed (reindexGL i (project i g k)) * g⁻¹)⁻¹ * k) = 1
    simp [project,mul_assoc]
  refine mem_trivialOn.2 fun w hw => Units.ext (Matrix.ext fun a c => ?_)
  rw [show b.atPlace w a c = atPlaces P b a c ⟨w, hw⟩ from rfl, h_one]
  by_cases ha : a = c <;> simp [ha]

variable [WeilData E] {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

include hS in
set_option maxHeartbeats 1000000 in
theorem up_preserves (hK : ∀ k ∈ K, k ∈ stdLevel E R ∧ MarkedRow S (i (.inr ())) k)
    (hlocal : ∀ k ∈ supportedOn R P, k ∈ stdLevel E R → MarkedRow S (i (.inr ())) k → k ∈ K)
    {φ : AlgForm R κ e} (hφ : φ ∈ levelSpace (algFormRep κ e) K) :
    upOperator (formRep i (basis (P := P) i S) κ e P) φ ∈ levelSpace (algFormRep κ e) K := by
  let g := basis (P := P) i S
  let π := formRep i g κ e P
  have hmem {a : GL (n ⊕ Unit) (LocProd P)} (ha : a ∈ mirabolic) : localPoint i g a ∈ K :=
    hlocal _ (localPoint_supported i a) (localPoint_marked i ha).1 (localPoint_marked i ha).2
  intro k
  let a := project (P := P) i g k.val
  have ha : a ∈ mirabolic := project_mem i hK k
  let b := (localPoint i g a)⁻¹ * k.val
  have hb : b ∈ trivialOn R P := project_away i g k.val
  have hfix {u : Gf E R} (hu : u ∈ K) : algFormRep κ e u φ = φ := by
    simpa using hφ ⟨u,hu⟩
  have hcomm : Commute (algFormRep κ e b) (upOperator π) :=
    commute_upOperator (π := π) fun u =>
      (commute_supportedOn_trivialOn (localPoint_supported (S := S) i u) hb).symm.map _
  have hbf : algFormRep κ e b (upOperator π φ) = upOperator π φ := by
    rw [← mul_apply_eq_comp,hcomm.eq,mul_apply_eq_comp,hfix (mul_mem (inv_mem (hmem ha)) k.prop)]
  change algFormRep κ e k.val (upOperator π φ) = (1 : K →* ℂ) k • upOperator π φ
  rw [show k.val = localPoint i g a * b from (mul_inv_cancel_left _ _).symm,map_mul,
    mul_apply_eq_comp,hbf,MonoidHom.one_apply,one_smul]
  exact mirabolic_fix_upOperator (π := π) (fun _ hu => hfix (hmem hu)) ha

end Colmez.Terminal
