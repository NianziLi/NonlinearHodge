import NonlinearBKNMorphism.Geometry.Correspondence.ProjectiveMonodromy

/-!
# Projective transformations on a holomorphic orbit

Projective linearity here concerns each automorphism separately. On
individual image lines the product identity already follows from the
action law. The affine chart of the embedding gives holomorphic lifts
on the same lines, even with discontinuous homogeneous representatives.
-/

noncomputable section
open NonlinearHodge.PaperGeometry
open NzLean.NonlinearHarmonicMetrics.Definition520
open ComplexFiberBundle.Geometry.FlatBundles
open ComplexFiberBundle.Geometry.FlatBundles.LinearSlice.Chow
open LinearSlice AffineCoordinates Equivariance JointAuxiliary
open scoped Manifold ContDiff Topology
open Filter Set

namespace NonlinearBKNMorphism.ProjectiveMonodromy

universe u
variable {I : Type} [Fintype I] {K : KahlerBase.{u}} {L : ReductiveOfKahlerType K}
  {c : Coordinates L.Y I}

/-- The action of every group element is induced by some projective
linear transformation. No compatibility of the choices is assumed. -/
def LinearOrbits (L : ReductiveOfKahlerType K) (c : Coordinates L.Y I) : Prop :=
  ∀ g : L.G.Points, ∃ R : (I → ℂ) ≃ₗ[ℂ] (I → ℂ),
    ∀ y, ∃ a : ℂ, a ≠ 0 ∧ R (c.lift y).ofLp = a • (c.lift (L.act g y)).ofLp

theorem Coordinates.lift_along {Y : ComplexManifold.{u}} (d : Coordinates Y I)
    {n : ℕ} (f : (Fin n → ℂ) → Y.carrier) (z : Fin n → ℂ)
    (hf : MDifferentiableAt 𝓘(ℂ,(Fin n → ℂ)) 𝓘(ℂ,Y.model) f z) :
    ∃ q : (Fin n → ℂ) → I → ℂ, DifferentiableAt ℂ q z ∧
      ∀ᶠ t in 𝓝 z, ∃ a : ℂ, a ≠ 0 ∧ q t = a • (d.lift (f t)).ofLp := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)
  let p := chartAt Y.model (f z)
  obtain ⟨i,hi⟩ : ∃ i, d.lift (f z) i ≠ 0 := by
    by_contra! h
    exact d.nonzero _ (by ext j; exact h j)
  let U : V I →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  have hu : U (d.lift (f z)) ≠ 0 := hi
  have hp : f z ∈ p.source := mem_chart_source _ _
  have hd : DifferentiableAt ℂ (p ∘ f) z :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((mdifferentiable_chart (I := 𝓘(ℂ,Y.model)) (f z)).mdifferentiableAt hp).comp z hf)
  let r := normalizedChartLift Y.model d.lift U (f z) ∘ (p ∘ f)
  have hr : DifferentiableAt ℂ r z := (d.analytic _ U hu).differentiableAt.comp z hd
  have he (t) (ht : f t ∈ p.source) : r t = (U (d.lift (f t)))⁻¹ • d.lift (f t) := by
    change (U (d.lift (p.symm (p (f t)))))⁻¹ • d.lift (p.symm (p (f t))) = _
    rw [p.left_inv ht]
  have h₀ : (U ∘ r) z ≠ 0 := by
    rw [Function.comp_apply,he z hp,map_smul,smul_eq_mul,inv_mul_cancel₀ hu]
    exact one_ne_zero
  refine ⟨e ∘ r,e.differentiableAt.comp z hr,?_⟩
  filter_upwards [hf.continuousAt.eventually (p.open_source.eventually_mem hp),
    (U.continuous.continuousAt.comp hr.continuousAt).eventually_ne h₀] with t ht ht'
  have hn : U (d.lift (f t)) ≠ 0 := by
    intro h
    apply ht'
    rw [Function.comp_apply,he t ht,h,inv_zero,zero_smul,map_zero]
  refine ⟨_,inv_ne_zero hn,?_⟩
  rw [Function.comp_apply,he t ht,map_smul]
  rfl

theorem plot_lift (c : Coordinates L.Y I) (y : L.Y.carrier)
    {n : ℕ} (p : (Fin n → ℂ) → L.G.Points) (hp : Differentiable ℂ (L.G.coord ∘ p))
    (z : Fin n → ℂ) :
    ∃ q : (Fin n → ℂ) → I → ℂ, DifferentiableAt ℂ q z ∧
      ∀ᶠ t in 𝓝 z, ∃ a : ℂ, a ≠ 0 ∧ q t = a • (c.lift (L.act (p t) y)).ofLp := by
  apply c.lift_along (fun t => L.act (p t) y) z
  exact (L.holomorphic n univ isOpen_univ p (fun _ => y) hp.differentiableOn
    mdifferentiableOn_const).mdifferentiableAt (univ_mem)

namespace LinearOrbits

variable (h : LinearOrbits L c)

def matrix (h : LinearOrbits L c) (g : L.G.Points) := (h g).choose

theorem represents (g : L.G.Points) (y : L.Y.carrier) :
    ∃ a : ℂ, a ≠ 0 ∧ h.matrix g (c.lift y).ofLp = a • (c.lift (L.act g y)).ofLp :=
  (h g).choose_spec y

theorem product_line (g k : L.G.Points) (y : L.Y.carrier) :
    ∃ a : ℂ, a ≠ 0 ∧ h.matrix (g*k) (c.lift y).ofLp =
      a • h.matrix g (h.matrix k (c.lift y).ofLp) := by
  obtain ⟨b,hb,eb⟩ := h.represents (g*k) y
  obtain ⟨d,hd,ed⟩ := h.represents k y
  obtain ⟨e,he,ee⟩ := h.represents g (L.act k y)
  have hm : L.act (g*k) y = L.act g (L.act k y) := by
    unfold ReductiveOfKahlerType.act
    rw [map_mul]
    rfl
  refine ⟨b / (d*e),div_ne_zero hb (mul_ne_zero hd he),?_⟩
  rw [eb,hm,ed,map_smul,ee,smul_smul d,smul_smul,div_mul_cancel₀ _ (mul_ne_zero hd he)]

theorem local_line (y : L.Y.carrier)
    {n : ℕ} (p : (Fin n → ℂ) → L.G.Points) (hp : Differentiable ℂ (L.G.coord ∘ p))
    (z : Fin n → ℂ) :
    ∃ q : (Fin n → ℂ) → I → ℂ, DifferentiableAt ℂ q z ∧
      ∀ᶠ t in 𝓝 z, ∃ a : ℂ, a ≠ 0 ∧ q t = a • h.matrix (p t) (c.lift y).ofLp := by
  obtain ⟨q,hq,hq'⟩ := plot_lift (L := L) c y p hp z
  refine ⟨q,hq,?_⟩
  filter_upwards [hq'] with t ht
  obtain ⟨b,hb,eb⟩ := ht
  obtain ⟨d,hd,ed⟩ := h.represents (p t) y
  refine ⟨b / d,div_ne_zero hb hd,?_⟩
  rw [eb,ed,smul_smul,div_mul_cancel₀ _ hd]

end LinearOrbits
end NonlinearBKNMorphism.ProjectiveMonodromy
