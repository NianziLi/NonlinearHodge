import ComplexFiberBundle.Geometry.HodgeVariation.DeRhamProjection

noncomputable section

open Set Filter Metric
open scoped Topology
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {f : X → S} {A : SmoothProjectiveCurves f}
  {L : ComplexLieChart e} {C : CurveCoordinates A}

open scoped Manifold
open scoped ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

open NonlinearHodge.PaperGeometry.MultiComplexRegularity


/-- Tangent coordinates are independent of the chosen geometric chart.
The derivative of a chart transition is invertible and intertwines the
projection derivatives, hence takes the tangent of the fixed fiber onto
the tangent of that same fiber in the other chart. -/
private theorem derivative_left_inverse (B D : QuotientChart L C)
    (x : B.D.Pts) (y : D.D.Pts) (he : B.c x = D.c y) :
    Function.LeftInverse (fderiv ℂ (D.transition B) y.val)
      (fderiv ℂ (B.transition D) x.val) := by
  have hx : x.val ∈ B.overlap D := ⟨x,⟨y,he.symm⟩,rfl⟩
  have hr := classifying_stable L C
  have h := (D.differentiableAt_transition B hr (B.transition_mem D hx)).hasFDerivAt.comp
      x.val (B.differentiableAt_transition D hr hx).hasFDerivAt
  rw [B.transition_apply D x y he] at h
  have hm : id =ᶠ[𝓝 x.val] D.transition B ∘ B.transition D := by
    filter_upwards [(B.open_overlap D).mem_nhds hx] with t ht
    exact (B.transition_inv D ht).symm
  have h₀ : HasFDerivAt id (ContinuousLinearMap.id ℂ _) x.val := hasFDerivAt_id _
  have hd := (h.congr_of_eventuallyEq hm).unique h₀
  exact fun v => DFunLike.congr_fun hd v

theorem tangent_transition (B D : QuotientChart L C)
    (x : B.D.Pts) (y : D.D.Pts) (he : B.c x = D.c y) {s : S} (hx : (B.c x).1 = s) :
    ∃ T : Coord B.D.dim ≃L[ℂ] Coord D.D.dim,
      (∀ v, T v = fderiv ℂ (B.transition D) x.val v) ∧
      ∀ v, fderiv ℂ (projectionIn D s) y.val (T v) =
        fderiv ℂ (projectionIn B s) x.val v := by
  let T := ContinuousLinearEquiv.equivOfInverse (fderiv ℂ (B.transition D) x.val)
    (fderiv ℂ (D.transition B) y.val) (derivative_left_inverse B D x y he)
    (derivative_left_inverse D B y x he.symm)
  refine ⟨T,fun _ => rfl,?_⟩
  have ht : x.val ∈ B.overlap D := ⟨x,⟨y,he.symm⟩,rfl⟩
  have hy : (D.c y).1 = s := by rw [← he,hx]
  have hd := (projection_regular D y hy).2.1.self_of_nhds.hasFDerivAt
  have h₁ := B.transition_apply D x y he
  rw [← h₁] at hd
  have hh := hd.comp x.val (B.differentiableAt_transition D
    (classifying_stable L C) ht).hasFDerivAt
  rw [h₁] at hh
  have heq : projectionIn B s =ᶠ[𝓝 x.val] projectionIn D s ∘ B.transition D := by
    filter_upwards [(B.open_overlap D).mem_nhds ht] with _ h
    obtain ⟨a,⟨b,hb⟩,rfl⟩ := h
    rw [Function.comp_apply,B.transition_apply D a b hb.symm,
      projectionIn_apply,projectionIn_apply,hb]
  have he' := (hh.congr_of_eventuallyEq heq).unique
    (projection_regular B x hx).2.1.self_of_nhds.hasFDerivAt
  exact fun v => DFunLike.congr_fun he' v

/-- A tangent vector of the fixed fiber represented by a real curve
in a geometric quotient chart. Both the point and the entire germ of
the curve belong to the actual fiber of the projection. -/
def FiberVelocity (B : QuotientChart L C) (s : S) (x : B.D.Pts)
    (v : Coord B.D.dim) : Prop :=
  ∃ γ : ℝ → B.D.Pts, γ 0 = x ∧ HasDerivAt (fun t => (γ t).val) v 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), (B.c (γ t)).1 = s

private theorem velocity_ker (B : QuotientChart L C) (x : B.D.Pts) {s : S}
    (hx : (B.c x).1 = s) (v : Coord B.D.dim) (hv : FiberVelocity B s x v) :
    v ∈ verticalTangent B s x := by
  obtain ⟨γ,h0,hγ,he⟩ := hv
  obtain ⟨_,hd,hπ⟩ := projection_regular B x hx
  have h₁ := hd.self_of_nhds.hasFDerivAt.restrictScalars ℝ
  rw [← h0] at h₁ hπ
  have h₂ := h₁.comp_hasDerivAt 0 hγ
  rw [h0] at h₂
  have hc : ContinuousAt γ 0 := tendsto_subtype_rng.mpr hγ.continuousAt
  have h₃ : (fun _ : ℝ => (0 : Coord (A.baseDimension s))) =ᶠ[𝓝 0]
      projectionIn B s ∘ (fun t => (γ t).val) := by
    filter_upwards [he,hc.eventually hπ] with t ht hq
    exact (hq.mp ht).symm
  exact (h₂.congr_of_eventuallyEq h₃).unique (hasDerivAt_const _ _)

variable [T2Space G] [ConnectedSpace G]

/-- Local straightening by a chart whose differential is the identity.
The new projection factors through the linear differential of the
original one in all nearby fibers. -/
theorem straighten {A : SmoothProjectiveCurves f}
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) (B : QuotientChart L (curveCoordinates A))
    (x : B.D.Pts) {s : S} (hx : (B.c x).1 = s) :
    ∃ a : OpenPartialHomeomorph (Coord B.D.dim) (Coord B.D.dim),
      x.val ∈ a.source ∧
      HasStrictFDerivAt a (ContinuousLinearMap.id ℂ _) x.val ∧
      HasStrictFDerivAt a.symm (ContinuousLinearMap.id ℂ _) (a x.val) ∧
      ∀ z, fderiv ℂ (projectionIn B s) x.val (a z) = projectionIn B s z := by
  let F := projectionIn B s
  let dF := fderiv ℂ F x.val
  obtain ⟨j,hj⟩ := projection_split genus hsemi B x hx
  let a := fun z => z + j (F z - dF z)
  have h : ∀ᶠ z in 𝓝 x.val, DifferentiableAt ℂ F z := (projection_regular B x hx).2.1
  have h' : HasStrictFDerivAt F dF x.val := by
    obtain ⟨W,hw,ho,hm⟩ := _root_.mem_nhds_iff.mp h
    have hc := differentiableOn_contDiffOn_complex ho
      (show DifferentiableOn ℂ F W from fun y hy => (hw hy).differentiableWithinAt)
    exact (hc.contDiffAt (ho.mem_nhds hm)).hasStrictFDerivAt
      h.self_of_nhds.hasFDerivAt (by simp)
  let I := ContinuousLinearEquiv.refl ℂ (Coord B.D.dim)
  have ha : HasStrictFDerivAt a (I : Coord B.D.dim →L[ℂ] Coord B.D.dim) x.val := by
    have he := j.hasStrictFDerivAt.comp x.val (h'.sub dF.hasStrictFDerivAt)
    simp only [sub_self,ContinuousLinearMap.comp_zero] at he
    have ht := (I.hasStrictFDerivAt (x := x.val)).add he
    rw [add_zero] at ht
    exact ht
  refine ⟨ha.toOpenPartialHomeomorph a,ha.mem_toOpenPartialHomeomorph_source,
    ha,ha.to_localInverse,?_⟩
  intro z
  change dF (z + j (F z - dF z)) = F z
  rw [map_add,show dF (j (F z - dF z)) = _ from hj _,add_sub_cancel]

theorem fiberVelocity_iff {A : SmoothProjectiveCurves f}
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) (B : QuotientChart L (curveCoordinates A))
    (x : B.D.Pts) {s : S} (hx : (B.c x).1 = s) (v : Coord B.D.dim) :
    FiberVelocity B s x v ↔ v ∈ verticalTangent B s x := by
  classical
  refine ⟨velocity_ker B x hx v,fun hv => ?_⟩
  obtain ⟨a,ha,_,hd,he⟩ := straighten genus hsemi B x hx
  let k := fun t : ℝ => a x.val + t • v
  have hk : HasDerivAt k v 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (a x.val))
  have h0 : k 0 = a x.val := by simp [k]
  let u := a.symm ∘ k
  have hu : HasDerivAt u v 0 := by
    rw [← h0] at hd
    exact (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hk
  have h₀ : u 0 = x.val := by
    rw [show u 0 = a.symm (k 0) from rfl,h0,a.left_inv ha]
  let γ := fun t => if h : u t ∈ B.D.region then (⟨u t,h⟩ : B.D.Pts) else x
  have hγ : (fun t => (γ t).val) =ᶠ[𝓝 0] u := by
    have hm : u 0 ∈ B.D.region := h₀.symm ▸ x.property
    filter_upwards [hu.continuousAt.eventually (B.openD.eventually_mem hm)] with t ht
    simp only [γ,dite_eq_left ht]
  have hγ0 : γ 0 = x := Subtype.ext (hγ.self_of_nhds.trans h₀)
  have hγ' := hu.congr_of_eventuallyEq hγ
  have hc : ContinuousAt γ 0 :=
    tendsto_subtype_rng.mpr hγ'.continuousAt
  obtain ⟨hp,_,hr⟩ := projection_regular B x hx
  rw [← hγ0] at hr
  have ht : k 0 ∈ a.target := h0.symm ▸ a.map_source ha
  refine ⟨γ,hγ0,hγ',?_⟩
  filter_upwards [hc.eventually hr,hγ,
    hk.continuousAt.eventually (a.open_target.eventually_mem ht)] with t hi hu' ht'
  apply hi.mpr
  rw [show (γ t).val = a.symm (k t) from hu',← he,a.right_inv ht']
  let m := (fderiv ℂ (projectionIn B s) x.val).restrictScalars ℝ
  have hv' : m v = 0 := hv
  have he' : m (a x.val) = 0 := (he x.val).trans hp
  change m (a x.val + t • v) = 0
  rw [map_add,map_smul,hv',he',smul_zero,add_zero]

/-- Tangent dimension on the smooth de Rham locus in any of its
geometric quotient charts. The vertical space is characterized by
velocities in the fixed fiber, and the ambient chart can be
straightened to take the fiber onto this linear subspace locally. -/
theorem deRhamTangentDimension {A : SmoothProjectiveCurves f}
    (genus : ∀ t, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f t) g)
    (hsemi : SemisimpleGroup G) (B : QuotientChart L (curveCoordinates A))
    (x : B.D.Pts) {s : S} (hx : (B.c x).1 = s) :
    ∃ T : Submodule ℝ (Coord B.D.dim),
      (∀ v, v ∈ T ↔ FiberVelocity B s x v) ∧
      (∃ a : OpenPartialHomeomorph (Coord B.D.dim) (Coord B.D.dim),
        x.val ∈ a.source ∧
        HasStrictFDerivAt a (ContinuousLinearMap.id ℂ _) x.val ∧
        HasStrictFDerivAt a.symm (ContinuousLinearMap.id ℂ _) (a x.val) ∧
        ∀ᶠ t in 𝓝 x, (B.c t).1 = s ↔ a t.val ∈ T) ∧
      Module.finrank ℝ (Coord B.D.dim) =
        Module.finrank ℝ (Coord (A.baseDimension s)) + Module.finrank ℝ T := by
  let m : Coord B.D.dim →ₗ[ℝ] Coord (A.baseDimension s) :=
    ((fderiv ℂ (projectionIn B s) x.val).restrictScalars ℝ).toLinearMap
  refine ⟨m.ker,fun v => (fiberVelocity_iff genus hsemi B x hx v).symm,?_,?_⟩
  · obtain ⟨a,ha,hd,hd',he⟩ := straighten genus hsemi B x hx
    refine ⟨a,ha,hd,hd',?_⟩
    filter_upwards [(projection_regular B x hx).2.2] with t ht
    rw [ht,← he]
    rfl
  · obtain ⟨j,hj⟩ := projection_split genus hsemi B x hx
    have hs : LinearMap.range m = ⊤ :=
      LinearMap.range_eq_top.mpr fun v => ⟨j v,hj v⟩
    have h := m.finrank_range_add_finrank_ker
    rw [hs,finrank_top] at h
    exact h.symm

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli
end
