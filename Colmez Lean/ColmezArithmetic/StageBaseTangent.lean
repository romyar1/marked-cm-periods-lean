import ColmezArithmetic.StageBaseChart

/-!
# Tangent maps of morphisms after extension

Pushing an infinitesimal point down the base-change square preserves its
coordinates in the two Lie charts. This identifies the entire tangent
matrix, including the diagonal maps of the prime-to-p factorizations.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez.HodgeChart
variable {K T : Type} [Field K] [NumberField K] [Field T] [NumberField T] [Algebra K T]
    {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
    {A' B' : Over (Spec (of (𝓞 T)))} [AddObj A'] [AddObj B']
    {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B] [ModuleObj O A'] [ModuleObj O B']
    {p : (Over.map (intBase K T)).obj A' ⟶ A} {q : (Over.map (intBase K T)).obj B' ⟶ B}
    {n : ℕ} {V : A.left.Opens} {z : Fin n → Γ(A.left,V)}
    {W : B.left.Opens} {w : Fin n → Γ(B.left,W)}
    {m d : O → Matrix (Fin n) (Fin n) (of K)}

set_option maxHeartbeats 600000 in
theorem push_tangent (h : IsGroupBaseChange (R := O) (intBase K T) p)
    (hz : IsLieChart A (genericBase K) V z m) (u : Fin n → T) :
    pushPoint p rfl (tangentOf (isLieChart_pullChart h hz) (genDualBase_eq T) u) =
      tangentOf hz (genDualBase_eq_of_algebra K T) u := by
  let v := tangentOf (isLieChart_pullChart h hz) (genDualBase_eq T) u
  have hv : IsInfinitesimal (dualFst T) (pushPoint p rfl v) :=
    (h.isInfinitesimal_push_iff _ rfl v).mpr
      (isInfinitesimal_tangentOf _ _ _)
  refine (existsUnique_tangent hz (genDualBase_eq_of_algebra K T) u).unique
    ⟨hv,fun i => ?_⟩ ⟨isInfinitesimal_tangentOf _ _ _,snd_tangentCoords_tangentOf _ _ _⟩
  rw [← h.tangentCoords_pull z rfl v]
  exact snd_tangentCoords_tangentOf _ _ _ _

set_option maxHeartbeats 850000 in
theorem extend_tangent (h : IsGroupBaseChange (R := O) (intBase K T) p)
    (h' : IsGroupBaseChange (R := O) (intBase K T) q)
    (f : A ⟶ B) [IsAdditive f] (f' : A' ⟶ B') [IsAdditive f']
    (hf : (Over.map (intBase K T)).map f' ≫ q = p ≫ f)
    (hz : IsLieChart A (genericBase K) V z m)
    (hw : IsLieChart B (genericBase K) W w d) :
    LinearMap.toMatrix' (tangentMapₗ f' (pullChart q w) (isLieChart_pullChart h hz)
      (isLieChart_pullChart h' hw) (genDualBase_eq T)) =
        (LinearMap.toMatrix' (tangentMapₗ f w hz hw (genDualBase_eq K))).map (algebraMap K T) := by
  let R := LinearMap.toMatrix' (tangentMapₗ f w hz hw (genDualBase_eq K))
  have H (u : Fin n → T) : tangentMap f' (pullChart q w) (isLieChart_pullChart h hz)
      (genDualBase_eq T) u = (R.map (algebraMap K T)).mulVec u := by
    refine Eq.trans ?_ (tangentMap_eq_mulVec f hz hw (genDualBase_eq_of_algebra K T) u)
    let v := tangentOf (isLieChart_pullChart h hz) (genDualBase_eq T) u
    have hs : pushPoint q rfl (v ≫ f') = pushPoint p rfl v ≫ f := by
      ext
      change (v.left ≫ f'.left) ≫ q.left = (v.left ≫ p.left) ≫ f.left
      have he : f'.left ≫ q.left = p.left ≫ f.left := congrArg CommaMorphism.left hf
      rw [Category.assoc,he,Category.assoc]
    rw [show pushPoint p rfl v = _ from push_tangent h hz u] at hs
    funext i
    change (tangentCoords (pullChart q w) (v ≫ f') i).snd = _
    rw [h'.tangentCoords_pull w rfl,hs]
    rfl
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro u
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,LinearMap.toMatrix'_mulVec]
  exact H u

end Colmez.HodgeChart
