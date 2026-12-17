import ColmezArithmetic.GoodWildChart

/-!
# One radius calculation for arbitrary ramification
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
open Local.Good Local.Ordinary Local.Fixed MvPowerSeries

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] (e : I ≃ InfinitePlace s.L)
    (P : Parameters I T p.val)

omit [IsGalois ℚ K] in
theorem integral_of_wildParameters (ha : SmoothAddition P)
    (hw : s.WildParameters M B p ι e P)
    (t : I → ℂ_[p.val]) (ht : ∀ i, ‖t i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) :
    ∀ j, Integral (rescale t (P.u j)) := by
  refine simultaneous ha t ?_ ?_
  · intro i
    rw [ht]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.property.one_le)
      (neg_nonpos.mpr (s.radius_nonneg M B p ι _))
  intro i
  obtain ⟨h,ram,d,k,hr,hd,H⟩ := hw i
  have he := residueRadius_eq_carry _ _ _ _ (Fin.pos k) k.val hr hd
  exact H.integral ((ht i).trans (congrArg (fun r : ℝ => (p.val : ℝ) ^ (-r)) he))

omit [IsGalois ℚ K] in
theorem cartierData_of_wild {L : Local.Family I p.val} {U : MvPowerSeries I ℂ_[p.val]}
    (hU : s.SmoothFrame M B p ι e P U) (hF : ∀ j, SmoothMatrix P U (L.F j))
    (ha : SmoothAddition P) (hw : s.WildParameters M B p ι e P) :
    s.CartierData M B p ι e L :=
  s.cartierData_of_smooth M B p ι e L
    ⟨T,inferInstance,P,U,hU,hF,s.integral_of_wildParameters M B p ι e P ha hw⟩

omit [IsGalois ℚ K] [Fintype I] [DecidableEq I] in
theorem row_card_le_one (hp : ¬p.val ∣ a.Q) {i : I} {h : ℕ} {d : ℕ → ℕ} (k : Fin h)
    (hd : ∀ n : ℕ, residueMarked (s.localType M) (s.label M (e i)) p (s.restricted M B p ι)
      (n+1) = d ((k.val+n+1) % h)) (r : Fin h) : d r ≤ 1 := by
  let n := r.val + h - k.val - 1
  have hn : (k.val + n + 1) % h = r.val := by
    rw [show k.val + n + 1 = r.val + h by unfold n; omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt r.isLt]
  have hk := hd n
  rw [hn] at hk
  have hc := (residueFiber_card (s.label M (e i)) p (s.restricted M B p ι)
    (n+1)).trans (s.good_unramified p _ hp)
  exact hk.symm.le.trans ((card_filter_le _ _).trans_eq hc)
end Colmez.ChosenBottom.Stage
