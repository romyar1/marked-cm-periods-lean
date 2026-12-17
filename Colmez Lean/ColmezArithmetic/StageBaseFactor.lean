import ColmezArithmetic.StageBaseTangent

/-!
# The prime-to-p factorizations over the larger field

The integers and the CM scalar stay fixed. Both arrows in each
factorization are obtained with the same pullback functor.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez.HodgeChart
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    (T : Type) [Field T] [NumberField T] [Algebra K T]
    {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {n : ℕ} {V : A.left.Opens} {z : Fin n → Γ(A.left,V)}
    {W : B.left.Opens} {w : Fin n → Γ(B.left,W)}
    {m d : 𝓞 E → Matrix (Fin n) (Fin n) (of K)}
omit [NumberField K] [NumberField T] [NumberField E] [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B] in
theorem extend_additive (f : A ⟶ B) [IsAdditive f] :
    IsAdditive ((Over.pullback (intBase K T)).map f) := by
  let b := intBase K T
  let α := isGroupBaseChange_counit (O := ℤ) (A := A) b
  let β := isGroupBaseChange_counit (O := ℤ) (A := B) b
  let p : (Over.map b).obj ((Over.pullback b).obj A) ⟶ A := (Over.mapPullbackAdj b).counit A
  let q : (Over.map b).obj ((Over.pullback b).obj B) ⟶ B := (Over.mapPullbackAdj b).counit B
  have h {U : Over (Spec (of (𝓞 T)))} (y : U ⟶ (Over.pullback b).obj A) :
      β.pointEquiv (y ≫ (Over.pullback b).map f) = α.pointEquiv y ≫ f := by
    change (Over.map b).map (y ≫ (Over.pullback b).map f) ≫ q = ((Over.map b).map y ≫ p) ≫ f
    have hh : (Over.map b).map ((Over.pullback b).map f) ≫ q = p ≫ f :=
      (Over.mapPullbackAdj b).counit.naturality f
    rw [Functor.map_comp,Category.assoc,hh,Category.assoc]
  apply isAdditive_of_universal
  apply β.pointEquiv.injective
  rw [β.pointEquiv.map_add,h,h,h,α.pointEquiv.map_add,add_comp]


omit [NumberField K] [NumberField T] [NumberField E] in
theorem extend_scalar (c : 𝓞 E) :
    (Over.pullback (intBase K T)).map (c • 𝟙 A) =
      c • 𝟙 ((Over.pullback (intBase K T)).obj A) := by
  let b := intBase K T
  let h := isGroupBaseChange_counit (O := 𝓞 E) (A := A) b
  let q : (Over.map b).obj ((Over.pullback b).obj A) ⟶ A := (Over.mapPullbackAdj b).counit A
  apply h.pointEquiv.injective
  rw [h.pointEquiv.map_smul]
  change (Over.map b).map ((Over.pullback b).map (c • 𝟙 A)) ≫ q =
    c • ((Over.map b).map (𝟙 _) ≫ q)
  refine ((Over.mapPullbackAdj b).counit.naturality (c • 𝟙 A)).trans ?_
  change q ≫ (c • 𝟙 A) = _
  rw [CategoryTheory.Functor.map_id,Category.id_comp,ModuleObj.comp_smul,Category.comp_id]

set_option maxHeartbeats 1100000 in
theorem extend_factor {D p : ℕ} {f : A ⟶ B}
    {hz : IsLieChart A (genericBase K) V z m} {hw : IsLieChart B (genericBase K) W w d}
    (h : HasPrimeToPFactorisation (E := E) p f D hz hw) :
    HasPrimeToPFactorisation (E := E) p ((Over.pullback (intBase K T)).map f) D
      (isLieChart_pullChart (isGroupBaseChange_counit (O := 𝓞 E) (A := A) (intBase K T)) hz)
      (isLieChart_pullChart (isGroupBaseChange_counit (O := 𝓞 E) (A := B) (intBase K T)) hw) := by
  obtain ⟨δ,k,N,a,b,β,γ,hβ,hγ,u,v,hδ,hk,hN,ha,hb,hβγ,hf,hu,hv,he⟩ := h
  let G := Over.pullback (intBase K T)
  have : IsAdditive (G.map β) := extend_additive T β
  have : IsAdditive (G.map γ) := extend_additive T γ
  let hA := isGroupBaseChange_counit (O := 𝓞 E) (A := A) (intBase K T)
  let hB := isGroupBaseChange_counit (O := 𝓞 E) (A := B) (intBase K T)
  refine ⟨δ,k,N,a,b,G.map β,G.map γ,inferInstance,inferInstance,
    algebraMap K T ∘ u,algebraMap K T ∘ v,hδ,hk,hN,ha,hb,?_,?_,?_,?_,he⟩
  · rw [← G.map_comp,hβγ]
    exact extend_scalar T _
  · rw [← extend_scalar,← extend_scalar,← Functor.map_comp,hf,Functor.map_comp]
  · rw [extend_tangent hA hB β (G.map β)
      ((Over.mapPullbackAdj (intBase K T)).counit.naturality β) hz hw,hu]
    exact Matrix.diagonal_map (map_zero (algebraMap K T))
  · rw [extend_tangent hB hA γ (G.map γ)
      ((Over.mapPullbackAdj (intBase K T)).counit.naturality γ) hw hz,hv]
    exact Matrix.diagonal_map (map_zero (algebraMap K T))

end Colmez.HodgeChart
