import ColmezArithmetic.EquivariantTangent
import ColmezArithmetic.Polarization

/-!
# Prime-to-p factorization before choosing coordinates

The factorization conditions refer only to morphisms of the schemes
and to norms of CM integers. All matrix conditions are deduced from
equivariance, and nonvanishing follows already from the factor at two.
-/
noncomputable section
open New New.Arakelov CategoryTheory AlgebraicGeometry CommRingCat NumberField
open scoped Classical
namespace Colmez
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] {n : ℕ}

section
variable {A B : Over (Spec (of (𝓞 L)))} [AddObj A] [AddObj B]

def CMFactor (E : Type) [Field E] [NumberField E] [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (p : ℕ) (f : A ⟶ B) (D : ℕ) : Prop :=
  ∃ (δ : 𝓞 E) (m N a b : ℤ) (β : A ⟶ B) (γ : B ⟶ A) (_ : IsAdditive β) (_ : IsAdditive γ),
    CMLinear E β ∧ CMLinear E γ ∧ δ ≠ 0 ∧ ¬(p : ℤ) ∣ m ∧ ¬(p : ℤ) ∣ N ∧
    ¬(p : ℤ) ∣ a ∧ ¬(p : ℤ) ∣ b ∧ β ≫ γ = (N : 𝓞 E) • 𝟙 A ∧
    f ≫ ((m : 𝓞 E) • 𝟙 B) = β ≫ (δ • 𝟙 B) ∧ (a : ℚ) * Algebra.norm ℚ (δ : E) = b * D

structure IntegralIsogeny (E : Type) [Field E] [NumberField E]
    (A B : Over (Spec (of (𝓞 L)))) [AddObj A] [AddObj B] [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B] where
  f : A ⟶ B
  [additive : IsAdditive f]
  linear : CMLinear E f
  degree : ℕ
  degree_ne : degree ≠ 0
  kernel : ∀ σ : L →+* ℂ, Nat.card (compHom f (T := Over.mk (complexBase σ))).ker = degree
  factor : ∀ p : ℕ, p.Prime → CMFactor E p f degree

variable [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    {e : Fin n → E →ₐ[ℚ] L}
    {V : A.left.Opens} {z : Fin n → Γ(A.left, V)}
    {V' : B.left.Opens} {z' : Fin n → Γ(B.left, V')}

theorem CMFactor.in_chart {f : A ⟶ B} {p D : ℕ} (h : CMFactor E p f D)
    (hz : IsLieChart A (genericBase L) V z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))
    (hw : IsLieChart B (genericBase L) V' z' (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))
    (hi : Function.Injective e) : HasPrimeToPFactorisation (E := E) p f D hz hw := by
  obtain ⟨δ,m,N,a,b,β,γ,_,_,hβ,hγ,hδ,hm,hN,ha,hb,h₁,h₂,h₃⟩ := h
  obtain ⟨u,hu⟩ := tangent_diagonal hz hw hi hβ
  obtain ⟨v,hv⟩ := tangent_diagonal hw hz hi hγ
  exact ⟨δ,m,N,a,b,β,γ,inferInstance,inferInstance,u,v,hδ,hm,hN,ha,hb,h₁,h₂,hu,hv,h₃⟩

end

variable {C D : HodgeChart L n} [ModuleObj (𝓞 E) C.A] [ModuleObj (𝓞 E) D.A]
    {e : Fin n → E →ₐ[ℚ] L}

set_option maxHeartbeats 1000000 in
theorem IntegralIsogeny.in_chart (u : IntegralIsogeny E C.A D.A)
    (hz : IsLieChart C.A (genericBase L) C.V C.z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))
    (hw : IsLieChart D.A (genericBase L) D.V D.z (fun a : 𝓞 E => Matrix.diagonal fun i => e i a))
    (hi : Function.Injective e) :
    ∃ v : HodgeChart.Isogeny C D e, (∀ a i j, i ≠ j → v.m a i j = 0) ∧
      (∀ a i j, i ≠ j → v.m' a i j = 0) := by
  let := u.additive
  have hf := fun p hp => (u.factor p hp).in_chart hz hw hi
  obtain ⟨c,hc⟩ := tangent_diagonal hz hw hi u.linear
  let v : HodgeChart.Isogeny C D e :=
    { m := fun a => Matrix.diagonal fun i => e i a
      m' := fun a => Matrix.diagonal fun i => e i a
      hC := hz
      hD := hw
      label := fun _ _ => Matrix.diagonal_apply_eq _ _
      label' := fun _ _ => Matrix.diagonal_apply_eq _ _
      f := u.f
      c := c
      nonzero := tangent_nonzero hz hw hc (hf 2 Nat.prime_two)
      tangent := hc
      degree := u.degree
      degree_ne := u.degree_ne
      kernel := u.kernel
      factor := hf }
  exact ⟨v,fun _ _ _ h => Matrix.diagonal_apply_ne _ h,fun _ _ _ h => Matrix.diagonal_apply_ne _ h⟩

end Colmez
