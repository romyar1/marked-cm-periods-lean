import SharedLean.CM.BettiLattice
import SharedLean.CM.Saturated

/-!
# Saturated inclusions of integral period lattices

The characters can occur with arbitrary multiplicity on the larger
space. Intersecting the smaller complex space with the full lattice
gives a saturated module over the ring of integers.
-/
noncomputable section
open NumberField Module
namespace SharedLean.CM
variable {E I J : Type*} [Field E] [NumberField E]
    {τ : I → E →ₐ[ℚ] ℂ} {σ : J → E →ₐ[ℚ] ℂ}
    {Δ : Submodule ℤ (I → ℂ)} {Λ : Submodule ℤ (J → ℂ)}

def coords (τ : I → E →ₐ[ℚ] ℂ) (a : E) : I → ℂ := fun i => τ i a

@[instance_reducible] def StablePeriods.module (h : StablePeriods τ Δ) : Module (𝓞 E) Δ where
  smul a x := ⟨coords τ a * x.val,h a _ x.property⟩
  one_smul x := Subtype.ext (funext fun i => by
    change τ i (1 : E) * _ = _
    rw [map_one,one_mul])
  mul_smul a b x := Subtype.ext (funext fun i => by
    change τ i ((a : E) * b) * x.val i = τ i a * (τ i b * x.val i)
    rw [map_mul,mul_assoc])
  smul_zero a := Subtype.ext (mul_zero (coords τ (a : E)))
  zero_smul x := Subtype.ext (funext fun i => by
    change τ i (0 : E) * x.val i = 0
    rw [map_zero,zero_mul])
  add_smul a b x := Subtype.ext (funext fun i => by
    change τ i ((a : E) + b) * x.val i = τ i a * x.val i + τ i b * x.val i
    rw [map_add,add_mul])
  smul_add a x y := Subtype.ext (mul_add (coords τ (a : E)) x.val y.val)

theorem StablePeriods.retract [Module.Finite ℤ Λ] (h : StablePeriods τ Δ)
    (h' : StablePeriods σ Λ) (f : (I → ℂ) →ₗ[ℂ] (J → ℂ))
    (hf : Function.Injective f) (sat : ∀ x, f x ∈ Λ ↔ x ∈ Δ)
    (act : ∀ (x : I → ℂ) (a : E), f (coords τ a * x) = coords σ a * f x) :
    ∃ g : Λ →+ Δ, (∀ x : Δ, g ⟨f x,(sat _).2 x.property⟩ = x) ∧
      ∀ (a : 𝓞 E) (y : Λ),
        (g ⟨coords σ a * y.val,h' a _ y.property⟩).val = coords τ a * (g y).val := by
  let := h.module
  let := h'.module
  have : Module.Finite (𝓞 E) Λ := Module.Finite.of_restrictScalars_finite ℤ _ _
  let j : Δ →ₗ[𝓞 E] Λ :=
    { toFun := fun x => ⟨f x,(sat _).2 x.property⟩
      map_add' := fun x y => Subtype.ext (map_add f x.val y.val)
      map_smul' := fun a x => Subtype.ext (act x.val a) }
  have hi : Function.Injective j := fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))
  have ht : IsTorsionFree (𝓞 E) (Λ ⧸ LinearMap.range j) := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro a x
    induction x using Submodule.Quotient.induction_on with
    | _ v =>
      intro hzero
      by_cases ha : a = 0
      · exact Or.inl ha
      right
      rw [← Submodule.Quotient.mk_smul,Submodule.Quotient.mk_eq_zero] at hzero
      obtain ⟨w,hw⟩ := hzero
      have he : f w.val = coords σ a * v.val := congrArg Subtype.val hw
      let z := coords τ (a : E)⁻¹ * w.val
      have hz : f z = v.val := by
        rw [show z = _ from rfl,act,he]
        funext k
        have hn : σ k a ≠ 0 := (map_ne_zero _).mpr (fun h0 => ha (RingOfIntegers.ext h0))
        simp only [Pi.mul_apply,coords,map_inv₀,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨z,(sat z).mp ?_⟩,Subtype.ext hz⟩
      rw [hz]
      exact v.property
  obtain ⟨p,hp⟩ := saturated_retraction j hi ht
  exact ⟨p.toAddMonoidHom,hp,fun a v => congrArg Subtype.val (p.map_smul a v)⟩

end SharedLean.CM
