import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Group.Action.Faithful

/-! # Infinitesimal vector fields of a faithful action on ℂ²

For a holomorphic action on ℂ² the derivatives of the orbit maps span
a finite-dimensional invariant space. Its nonvanishing is deduced from
faithfulness in a single group chart around the identity.
-/

noncomputable section

open Set Metric Filter
open scoped Manifold Topology ContDiff
open NonlinearHodge.PaperGeometry

namespace ComplexFiberBundle.Geometry.FlatBundles.PlaneInfinitesimalAction

abbrev Plane := ℂ × ℂ

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {G E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace G] [ChartedSpace E G]
  [Group G] [MulAction G Plane]

local notation "IP" => 𝓘(ℂ,Plane)

/-- The derivative in the group variable in a chart at the identity.
Both the chart and the coordinate of the identity are explicit. -/
def orbitD (c : OpenPartialHomeomorph G E) (x : E) : E →ₗ[ℂ] (Plane → Plane) where
  toFun v p := fderiv ℂ (fun z => c.symm z • p) x v
  map_add' v w := by funext p; exact map_add _ _ _
  map_smul' b v := by funext p; exact map_smul _ _ _

variable (hmul : MDifferentiable (ModelWithCorners.prod 𝓘(ℂ,E) 𝓘(ℂ,E)) 𝓘(ℂ,E) (fun p : G × G => p.1 * p.2))
  (hact : MDifferentiable (ModelWithCorners.prod 𝓘(ℂ,E) IP) IP (fun p : G × Plane => p.1 • p.2))

include hact in
private theorem translate (g : G) (p : Plane) :
    DifferentiableAt ℂ (fun z : Plane => g • z) p := by
  have h₁ : MDifferentiableAt IP 𝓘(ℂ,E) (fun _ => g) p := mdifferentiableAt_const
  have h₂ : MDifferentiableAt IP IP id p := mdifferentiableAt_id
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((hact (g,p)).comp p (h₁.prodMk h₂))

include hact in
private theorem joint_action (c : OpenPartialHomeomorph G E)
    (hc : c.MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E)) (z : E × Plane) (hz : z.1 ∈ c.target) :
    DifferentiableAt ℂ (fun q : E × Plane => c.symm q.1 • q.2) z := by
  have h₁ := (hc.mdifferentiableAt_symm hz).comp z
    (ContinuousLinearMap.fst ℂ E Plane).differentiableAt.mdifferentiableAt
  have h₂ := ((ContinuousLinearMap.snd ℂ E Plane).differentiableAt (x := z)).mdifferentiableAt
  exact mdifferentiableAt_iff_differentiableAt.mp
    ((hact _).comp z (h₁.prodMk h₂))

include hact in
private theorem orbit_regular (c : OpenPartialHomeomorph G E)
    (hc : c.MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E)) {x : E} (hx : x ∈ c.target) (p : Plane) :
    DifferentiableAt ℂ (fun z : E => c.symm z • p) x :=
  (joint_action hact c hc (x,p) hx).comp (f := fun z : E => (z,p)) x
    (differentiableAt_id.prodMk (differentiableAt_const p))

include hact in
/-- Joint holomorphicity makes the orbit derivatives holomorphic in the
point of the plane. -/
theorem orbitD_holomorphic [FiniteDimensional ℂ E] (c : OpenPartialHomeomorph G E)
    (hc : c.MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E)) {x : E} (hx : x ∈ c.target) (v : E) :
    Differentiable ℂ (orbitD c x v) := by
  let F := fun q : E × Plane => c.symm q.1 • q.2
  let U := c.target ×ˢ (univ : Set Plane)
  have ho : IsOpen U := c.open_target.prod isOpen_univ
  have hF : DifferentiableOn ℂ F U :=
    fun z hz => (joint_action hact c hc z hz.1).differentiableWithinAt
  have he : orbitD c x v = fun p => fderiv ℂ F (x,p) (v,0) := by
    funext p
    have inc : HasFDerivAt (fun z : E => (z,p))
        ((ContinuousLinearMap.id ℂ E).prod 0) x :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const p x)
    have hh := (joint_action hact c hc (x,p) hx).hasFDerivAt.comp
      (f := fun z : E => (z,p)) x inc
    exact DFunLike.congr_fun hh.fderiv v
  rw [he]
  intro p
  have H : ContDiffAt ℂ 2 F (x,p) :=
    ((MultiComplexRegularity.differentiableOn_analyticOnNhd ho hF).contDiffOn
      ho.uniqueDiffOn).contDiffAt (ho.mem_nhds ⟨hx,mem_univ p⟩)
  have d := (H.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have de : DifferentiableAt ℂ (fun z : Plane => (x,z)) p :=
    (differentiableAt_const x).prodMk differentiableAt_id
  exact (d.comp p de).clm_apply (differentiableAt_const (v,(0 : Plane)))

omit [MulAction G Plane] in
include hmul in
private theorem right_multiply (g : G) {a : E → G} {x : E}
    (ha : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) a x) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (fun z => a z * g) x :=
  (hmul (a x,g)).comp (f := fun z => (a z,g)) x (ha.prodMk mdifferentiableAt_const)

omit [MulAction G Plane] in
include hmul in
private theorem left_multiply (g : G) {a : E → G} {x : E}
    (ha : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) a x) :
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) (fun z => g * a z) x :=
  (hmul (g,a x)).comp (f := fun z => (g,a z)) x (MDifferentiableAt.prodMk mdifferentiableAt_const ha)

include hact in
/-- Differentiate the action of a group-valued map taking the value one.
The comparison with the local chart holds in a neighborhood of the given point. -/
private theorem derivative_at_unit (c : OpenPartialHomeomorph G E)
    (hc : c.MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E)) (hc₁ : (1 : G) ∈ c.source)
    {a : E → G} {x : E} (ha : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) a x) (h₁ : a x = 1)
    (v : E) (p : Plane) :
    fderiv ℂ (fun z => a z • p) x v =
      orbitD c (c 1) (fderiv ℂ (c ∘ a) x v) p := by
  have hx : a x ∈ c.source := h₁.symm ▸ hc₁
  have da := mdifferentiableAt_iff_differentiableAt.mp ((hc.mdifferentiableAt hx).comp x ha)
  have hg : (fun z => a z • p) =ᶠ[𝓝 x] (fun w => c.symm w • p) ∘ (c ∘ a) := by
    filter_upwards [ha.continuousAt (c.open_source.mem_nhds hx)] with z hz
    simp only [Function.comp_apply, c.left_inv hz]
  rw [hg.fderiv_eq, fderiv_comp x (orbit_regular hact c hc (c.map_source hx) p) da]
  rw [ContinuousLinearMap.comp_apply, Function.comp_apply, h₁]
  rfl

include hmul hact in
/-- Right translation transports the zero derivative at the identity to any
point of the chart. We only use the local connectedness of a ball in E. -/
private theorem derivative_vanishes (c : OpenPartialHomeomorph G E)
    (hc : c.MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E)) (hc₁ : (1 : G) ∈ c.source)
    (hz : ∀ v, orbitD c (c 1) v = 0) (p : Plane) {x : E} (hx : x ∈ c.target) :
    fderiv ℂ (fun z => c.symm z • p) x = 0 := by
  let a := fun z => c.symm z * (c.symm x)⁻¹
  have ha : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) a x :=
    right_multiply hmul _ (hc.mdifferentiableAt_symm hx)
  have h₁ : a x = 1 := mul_inv_cancel _
  have he : (fun z => c.symm z • p) = (fun z => a z • (c.symm x • p)) := by
    funext z
    simp only [a, mul_smul, inv_smul_smul]
  rw [he]
  apply ContinuousLinearMap.ext
  intro v
  rw [derivative_at_unit hact c hc hc₁ ha h₁, hz]
  rfl

include hmul hact in
/-- If every orbit derivative vanished, the entire ball would fix every
point of ℂ². A faithful action in positive dimension precludes this. -/
theorem orbitD_nonzero [FaithfulSMul G Plane] (hpos : 0 < Module.finrank ℂ E)
    (c : OpenPartialHomeomorph G E) (hc : c.MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E))
    (hc₁ : (1 : G) ∈ c.source) : ∃ v, orbitD c (c 1) v ≠ 0 := by
  by_contra! hz
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (c.open_target.mem_nhds (c.map_source hc₁))
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  have he : ∀ᶠ x in 𝓝[≠] (c 1), x ∈ ball (c 1) r ∧ x ≠ c 1 :=
    (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (show ∀ᶠ x in 𝓝 (c 1), x ∈ ball (c 1) r from Metric.ball_mem_nhds _ hr)).and
      self_mem_nhdsWithin
  obtain ⟨x, hx, hne⟩ := he.exists
  have hfix : c.symm x = c.symm (c 1) := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := Plane)
    intro p
    have hd : DifferentiableOn ℂ (fun z => c.symm z • p) (ball (c 1) r) :=
      fun z h => (orbit_regular hact c hc (hsub h) p).differentiableWithinAt
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (c 1) r).isPreconnected hd
      (fun _ h => derivative_vanishes hmul hact c hc hc₁ hz p (hsub h)) hx (mem_ball_self hr)
  exact hne (c.symm.injOn (hsub hx) (c.map_source hc₁) hfix)

include hmul hact in
/-- The pushforward of the infinitesimal field of v is the infinitesimal
field of the differential of conjugation by g applied to v. -/
theorem orbitD_equivariant (c : OpenPartialHomeomorph G E)
    (hc : c.MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E)) (hc₁ : (1 : G) ∈ c.source)
    (g : G) (v : E) (p : Plane) :
    orbitD c (c 1) (fderiv ℂ (fun z => c (g * c.symm z * g⁻¹)) (c 1) v) (g • p) =
      fderiv ℂ (fun q : Plane => g • q) p (orbitD c (c 1) v p) := by
  let a := fun z => g * c.symm z * g⁻¹
  have ha : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,E) a (c 1) :=
    right_multiply hmul g⁻¹ (left_multiply hmul g
      (hc.mdifferentiableAt_symm (c.map_source hc₁)))
  have h₁ : a (c 1) = 1 := by simp [a,c.left_inv hc₁]
  have he : (fun z => a z • (g • p)) =
      (fun q : Plane => g • q) ∘ (fun z => c.symm z • p) := by
    funext z
    simp only [a, mul_smul, inv_smul_smul, Function.comp_apply]
  have h := derivative_at_unit hact c hc hc₁ ha h₁ v (g • p)
  rw [he, fderiv_comp (c 1) (translate hact g _) (orbit_regular hact c hc (c.map_source hc₁) p),
    ContinuousLinearMap.comp_apply, c.left_inv hc₁, one_smul] at h
  exact h.symm

/-- Every faithful holomorphic action of a positive finite-dimensional
complex Lie group on ℂ² preserves a nonzero finite-dimensional complex
space of holomorphic vector fields. The group can be disconnected.
Only holomorphicity of multiplication is used for the group operations. -/
theorem exists_invariant [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) 1 G]
    [FaithfulSMul G Plane]
    (hpos : 0 < Module.finrank ℂ E)
    (hmul : MDifferentiable ((𝓘(ℂ,E)).prod 𝓘(ℂ,E)) 𝓘(ℂ,E)
      (fun p : G × G => p.1 * p.2))
    (hact : MDifferentiable ((𝓘(ℂ,E)).prod IP) IP
      (fun p : G × Plane => p.1 • p.2)) :
    ∃ V : Submodule ℂ (Plane → Plane), FiniteDimensional ℂ V ∧
      (∃ v ∈ V, v ≠ 0) ∧ (∀ v ∈ V, Differentiable ℂ v) ∧
      ∀ (g : G) (v : Plane → Plane), v ∈ V → ∃ u ∈ V,
        ∀ p, u (g • p) = fderiv ℂ (fun q : Plane => g • q) p (v p) := by
  let c := chartAt E (1 : G)
  have hc : c.MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) := mdifferentiable_chart (1 : G)
  have hc₁ : (1 : G) ∈ c.source := mem_chart_source _ _
  refine ⟨LinearMap.range (orbitD c (c 1)), inferInstance, ?_, ?_, ?_⟩
  · obtain ⟨v,hv⟩ := orbitD_nonzero hmul hact hpos c hc hc₁
    exact ⟨_, ⟨v,rfl⟩, hv⟩
  · rintro _ ⟨v,rfl⟩
    exact orbitD_holomorphic hact c hc (c.map_source hc₁) v
  · rintro g _ ⟨v,rfl⟩
    exact ⟨_, ⟨fderiv ℂ (fun z => c (g * c.symm z * g⁻¹)) (c 1) v,rfl⟩,
      orbitD_equivariant hmul hact c hc hc₁ g v⟩

end ComplexFiberBundle.Geometry.FlatBundles.PlaneInfinitesimalAction
end
