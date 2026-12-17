import SharedLean.CM.PeriodModule

/-!
# Extension of integral CM retractions to complex coordinates

A real linear extension commutes with integral multiplication by the
lattice spanning property. Spanning the smaller space by the character
values makes that extension complex linear, even with repeated labels
in the larger space.
-/
noncomputable section
open NumberField Module Submodule
open scoped Classical
namespace SharedLean.CM
variable {E I J : Type*} [Field E] [NumberField E] [Fintype J]
    {τ : I → E →ₐ[ℚ] ℂ} {σ : J → E →ₐ[ℚ] ℂ}
    {Δ : Submodule ℤ (I → ℂ)} {Λ : Submodule ℤ (J → ℂ)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem extend_lattice_additive (g : Λ →+ Δ) :
    ∃ T : (J → ℂ) →ₗ[ℝ] (I → ℂ), ∀ v : Λ, T v.val = (g v).val := by
  let B := finBasis ℤ Λ
  let T := (B.ofZLatticeBasis ℝ Λ).constr ℝ fun k => (g (B k)).val
  have e : (T.restrictScalars ℤ).comp Λ.subtype = Δ.subtype.comp g.toIntLinearMap := by
    apply B.ext
    intro k
    change T (B k : J → ℂ) = (g (B k)).val
    rw [← B.ofZLatticeBasis_apply ℝ Λ]
    exact Basis.constr_basis _ _ _ _
  exact ⟨T,fun v => LinearMap.congr_fun e v⟩

theorem StablePeriods.linear_retract (h : StablePeriods τ Δ)
    (h' : StablePeriods σ Λ) (f : (I → ℂ) →ₗ[ℂ] (J → ℂ))
    (hf : Function.Injective f) (sat : ∀ x, f x ∈ Λ ↔ x ∈ Δ)
    (act : ∀ (x : I → ℂ) (a : E), f (coords τ a * x) = coords σ a * f x)
    (r : J → I) (hr : ∀ j, σ j = τ (r j))
    (sp : span ℝ (Set.range fun a : 𝓞 E => coords τ a) = ⊤)
    (full : span ℝ (Δ : Set (I → ℂ)) = ⊤) :
    ∃ T : (J → ℂ) →ₗ[ℂ] (I → ℂ), T.comp f = LinearMap.id ∧
      (∀ y ∈ Λ, T y ∈ Δ) ∧ ∀ (d : I → ℂ) y, T ((d ∘ r) * y) = d * T y := by
  obtain ⟨g,left,linear⟩ := h.retract h' f hf sat act
  obtain ⟨G,hG⟩ := extend_lattice_additive g
  have ha (a : 𝓞 E) (y : J → ℂ) : G (coords σ a * y) = coords τ a * G y := by
    have hy : y ∈ span ℝ (Λ : Set (J → ℂ)) := by rw [IsZLattice.span_top]; trivial
    induction hy using span_induction with
    | mem y hy =>
      exact (hG ⟨_,h' a y hy⟩).trans ((linear a ⟨y,hy⟩).trans
        (congrArg (coords τ a * ·) (hG ⟨y,hy⟩).symm))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,map_add,mul_add]
    | smul c y _ hy => rw [mul_smul_comm,map_smul,hy,map_smul,mul_smul_comm]
  have comm (d : I → ℂ) (y : J → ℂ) : G ((d ∘ r) * y) = d * G y := by
    have hd : d ∈ span ℝ (Set.range fun a : 𝓞 E => coords τ a) := by rw [sp]; trivial
    induction hd using span_induction with
    | mem z hz =>
      obtain ⟨a,rfl⟩ := hz
      have e : (coords τ a) ∘ r = coords σ a := by
        funext j
        simp only [Function.comp_apply,coords,hr]
      rw [e,ha]
    | zero => change G (0 * y) = 0 * G y; simp
    | add b c _ _ hb hc =>
      change G (((b ∘ r) + (c ∘ r)) * y) = _
      rw [add_mul,map_add,hb,hc,add_mul]
    | smul c d _ hd =>
      change G ((c • (d ∘ r)) * y) = _
      rw [smul_mul_assoc,map_smul,hd,smul_mul_assoc]
  let T : (J → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := G
      map_add' := G.map_add
      map_smul' := fun c y => comm (fun _ => c) y }
  refine ⟨T,?_,?_,comm⟩
  · have e : (T.comp f).restrictScalars ℝ = LinearMap.id := by
      apply LinearMap.ext_on full
      intro x hx
      exact (hG ⟨f x,(sat x).2 hx⟩).trans (congrArg Subtype.val (left ⟨x,hx⟩))
    exact LinearMap.ext (fun x => LinearMap.congr_fun e x)
  · intro y hy
    change G y ∈ Δ
    rw [hG ⟨y,hy⟩]
    exact (g ⟨y,hy⟩).property

end SharedLean.CM
