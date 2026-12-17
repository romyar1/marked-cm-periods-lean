import ColmezArithmetic.StageBaseFactor

/-!
# Pullback of the polarizing isogeny

The kernel on each complex fibre is identified by an equivalence, so
the same degree works at all embeddings of the extension.
-/
noncomputable section
open New New.Arakelov New.Variety CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez.HodgeChart
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    (T : Type) [Field T] [NumberField T] [Algebra K T]
    {n : ℕ} {C D : HodgeChart K n} {e : Fin n → E →ₐ[ℚ] K}

set_option maxHeartbeats 800000 in
theorem extend_kernel (f : C.A ⟶ D.A) [IsAdditive f] (σ : T →+* ℂ) :
    let f' : (C.extend T).A ⟶ (D.extend T).A := (Over.pullback (intBase K T)).map f
    letI : IsAdditive f' := extend_additive T f
    Nat.card (compHom f' (T := Over.mk (complexBase σ))).ker =
    Nat.card (compHom f (T := Over.mk (complexBase (σ.comp (algebraMap K T))))).ker := by
  intro f'
  let α := C.restrictPoints T σ
  let β := D.restrictPoints T σ
  have comm (v : Over.mk (complexBase σ) ⟶ (C.extend T).A) :
      β (v ≫ f') = α v ≫ f := by
    have h : f'.left ≫ (D.projection T).left = (C.projection T).left ≫ f.left :=
      congrArg CommaMorphism.left ((Over.mapPullbackAdj (intBase K T)).counit.naturality f)
    ext
    change (v.left ≫ f'.left) ≫ (D.projection T).left =
      (v.left ≫ (C.projection T).left) ≫ f.left
    exact (Category.assoc v.left f'.left (D.projection T).left).trans
      ((congrArg (fun a => v.left ≫ a) h).trans (Category.assoc v.left (C.projection T).left f.left).symm)
  apply Nat.card_congr
  refine Equiv.subtypeEquiv α.toEquiv (fun v => ?_)
  change v ≫ f' = 0 ↔ α v ≫ f = 0
  rw [← comm,β.map_eq_zero_iff]

set_option maxHeartbeats 1700000 in
def Isogeny.extend (u : Isogeny C D e) (κ : K →ₐ[ℚ] T)
    (hκ : κ.toRingHom = algebraMap K T) :
    Isogeny (C.extend T) (D.extend T) (fun i => κ.comp (e i)) := by
  let := u.action
  let := u.action'
  let := u.additive
  let b := intBase K T
  have : IsAdditive ((Over.pullback b).map u.f) := extend_additive T u.f
  let α : ModuleObj (𝓞 E) (C.extend T).A :=
    (inferInstance : ModuleObj (𝓞 E) ((Over.pullback (intBase K T)).obj C.A))
  let β : ModuleObj (𝓞 E) (D.extend T).A :=
    (inferInstance : ModuleObj (𝓞 E) ((Over.pullback (intBase K T)).obj D.A))
  let p := isGroupBaseChange_counit (O := 𝓞 E) (A := C.A) b
  let q := isGroupBaseChange_counit (O := 𝓞 E) (A := D.A) b
  have h (y : K) : algebraMap K T y = κ y := DFunLike.congr_fun hκ.symm y
  refine { action := α
           action' := β
           m := fun a => (u.m a).map (ofHom (algebraMap K T))
           m' := fun a => (u.m' a).map (ofHom (algebraMap K T))
           hC := isLieChart_pullChart p u.hC
           hD := isLieChart_pullChart q u.hD
           label := fun a i => ?_
           label' := fun a i => ?_
           f := (Over.pullback b).map u.f
           additive := extend_additive T u.f
           c := algebraMap K T ∘ u.c
           nonzero := fun i => (map_ne_zero _).mpr (u.nonzero i)
           tangent := ?_
           degree := u.degree
           degree_ne := u.degree_ne
           kernel := fun σ => (extend_kernel T u.f σ).trans (u.kernel _)
           factor := fun p hp => extend_factor T (u.factor p hp) }
  · exact (congrArg (algebraMap K T) (u.label a i)).trans (h _)
  · exact (congrArg (algebraMap K T) (u.label' a i)).trans (h _)
  · have hh := extend_tangent p q u.f ((Over.pullback b).map u.f)
      ((Over.mapPullbackAdj b).counit.naturality u.f) u.hC u.hD
    rw [u.tangent,Matrix.diagonal_map (map_zero (algebraMap K T))] at hh
    exact hh

end Colmez.HodgeChart
