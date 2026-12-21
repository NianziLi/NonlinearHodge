import NonlinearBKNMorphism.Geometry.Correspondence.ProductCharts

/-!
# Change of fiber variables between two product trivializations

The change of fiber variables is defined by identifying the same
point of the total space. Its coordinate derivative is the lower
right block of the full transition derivative. The first row is
determined by the base coordinate change, giving the factorization
of the absolute Jacobian.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open Coupling Graphs.GraphVolume MeasureTheory Filter
open scoped Manifold Topology

variable {B V S F X : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
    [TopologicalSpace S] [MeasurableSpace S] [ChartedSpace B S]
    [TopologicalSpace F] [MeasurableSpace F] [ChartedSpace V F]
    [TopologicalSpace X] [MeasurableSpace X] [ChartedSpace (B × V) X]
    {μ : Measure X} {ν : Measure (B × V)} {σ : Measure S} {τ : Measure B}
    {δ : Measure F} {dV : Measure V} {n : ℕ} {T : VolumeAtlas μ ν}
    {g : Balanced T n} {A : VolumeAtlas σ τ} {C : VolumeAtlas δ dV}
    {π : X → S}


namespace ProductCharts
variable (P : ProductCharts T A C π)

def atPoint (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) :
    F ≃ {x // π x = s} :=
  (P.fiber i _ ((A.patch i).chart.map_source hi)).trans
    { toFun x := ⟨x.val,x.property.trans ((A.patch i).chart.left_inv hi)⟩
      invFun x := ⟨x.val,x.property.trans ((A.patch i).chart.left_inv hi).symm⟩
      left_inv _ := rfl
      right_inv _ := rfl }

theorem point_inside (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (a : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source) :
    (P.atPoint i s hi y).val ∈ (T.patch (P.patch i a)).chart.source :=
  P.inside i _ ((A.patch i).chart.map_source hi) a y ha

theorem point_product (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (a : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source) :
    (T.patch (P.patch i a)).chart (P.atPoint i s hi y).val =
      ((A.patch i).chart s,(C.patch a).chart y) :=
  P.product i _ ((A.patch i).chart.map_source hi) a y ha

theorem point_continuous (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) :
    Continuous (P.atPoint i s hi) := by
  apply continuous_induced_rng.mpr
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨a,ha⟩ := C.covers y
  let p := (T.patch (P.patch i a)).chart
  let b := (A.patch i).chart s
  let c := (C.patch a).chart
  have hz : (b,c y) ∈ p.target :=
    P.in_product i b ((A.patch i).chart.map_source hi) a _ (c.map_source ha)
  have hc : ContinuousAt (fun z => (b,c z)) y :=
    continuousAt_const.prodMk (c.continuousAt ha)
  apply ((p.symm.continuousAt hz).comp (f := fun z => (b,c z)) hc).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds ha] with z hz'
  have h := p.left_inv (P.point_inside i s hi a z hz')
  rw [P.point_product i s hi a z hz'] at h
  exact h.symm

/-- The base coordinate of the total chart agrees locally with the
chart of the projection. The chart may extend beyond the rectangle. -/
theorem projection_germ (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (a : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source) :
    let p := (T.patch (P.patch i a)).chart
    let c := (A.patch i).chart
    (fun x => (p x).1) =ᶠ[𝓝 (P.atPoint i s hi y).val] c ∘ π := by
  intro p c
  let d := (C.patch a).chart
  have hx := P.point_inside i s hi a y ha
  have hz : p (P.atPoint i s hi y).val ∈ c.target ×ˢ d.target := by
    rw [P.point_product i s hi a y ha]
    exact ⟨c.map_source hi,d.map_source ha⟩
  filter_upwards [p.open_source.mem_nhds hx,
    (p.continuousAt hx).eventually ((c.open_target.prod d.open_target).eventually_mem hz)] with x hp ht
  have he := P.inverse_product i (p x).1 ht.1 a (p x).2 ht.2
  change p.symm (p x) = _ at he
  rw [p.left_inv hp] at he
  have eq : π x = c.symm (p x).1 :=
    (congrArg π he).trans (P.fiber i _ ht.1 _).property
  rw [Function.comp_apply, eq, c.right_inv ht.1]

theorem change_fst (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source)
    (a d : Fin C.count) (y z : F) (ha : y ∈ (C.patch a).chart.source)
    (hd : z ∈ (C.patch d).chart.source)
    (same : (P.atPoint j s hj z).val = (P.atPoint i s hi y).val)
    (hq : (P.atPoint i s hi y).val ∈ (T.patch (P.patch j d)).chart.source) (u : B × V) :
    (T.baseChange (P.patch i a) (P.patch j d) (P.atPoint i s hi y).val
      (P.point_inside i s hi a y ha) hq u).1 = A.baseChange i j s hi hj u.1 := by
  let p := (T.patch (P.patch i a)).chart
  let q := (T.patch (P.patch j d)).chart
  let c := (A.patch i).chart
  let e := (A.patch j).chart
  let x := (P.atPoint i s hi y).val
  have hp := P.point_inside i s hi a y ha
  have hh := P.projection_germ j s hj d z hd
  rw [same] at hh
  have h : Prod.fst ∘ (q ∘ p.symm) =ᶠ[𝓝 (p x)] (e ∘ c.symm) ∘ Prod.fst := by
    have hy : p x ∈ c.target ×ˢ (C.patch a).chart.target := by
      rw [P.point_product i s hi a y ha]
      exact ⟨c.map_source hi,(C.patch a).chart.map_source ha⟩
    have hc : Tendsto p.symm (𝓝 (p x)) (𝓝 x) := by
      simpa only [ContinuousAt, p.left_inv hp] using p.symm.continuousAt (p.map_source hp)
    filter_upwards [hc.eventually hh,
      (c.open_target.prod (C.patch a).chart.open_target).mem_nhds hy] with t ht hu
    have he := P.inverse_product i t.1 hu.1 a t.2 hu.2
    have proj : π (p.symm t) = c.symm t.1 :=
      (congrArg π he).trans (P.fiber i _ hu.1 _).property
    exact ht.trans (congrArg e proj)
  have tq : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) q (p.symm (p x)) := by
    rw [p.left_inv hp]
    exact T.chart_diff _ _ hq
  have te : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) e (c.symm (c s)) := by
    rw [c.left_inv hi]
    exact A.chart_diff _ _ hj
  have h₁ := (mdifferentiableAt_iff_differentiableAt.mp
    (tq.comp (p x) (T.inverse_diff _ _ (p.map_source hp)))).hasFDerivAt
  have h₂ := (mdifferentiableAt_iff_differentiableAt.mp
    (te.comp (c s) (A.inverse_diff _ _ (c.map_source hi)))).hasFDerivAt
  have hf : (p x).1 = c s := congrArg Prod.fst (P.point_product i s hi a y ha)
  rw [← hf] at h₂
  have eq := ((hasFDerivAt_fst (𝕜 := ℝ)).comp (p x) h₁).unique
    ((h₂.comp (p x) (hasFDerivAt_fst (𝕜 := ℝ))).congr_of_eventuallyEq h)
  rw [hf] at eq
  have h' : (fderiv ℝ (q ∘ p.symm) (p x) u).1 = fderiv ℝ (e ∘ c.symm) (c s) u.1 :=
    DFunLike.congr_fun eq u
  rw [← T.baseChange_eq _ _ _ hp hq, ← A.baseChange_eq _ _ _ hi hj] at h'
  exact h'

variable [CompactSpace F] [T2Space X]

def pointHomeomorph (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) :
    F ≃ₜ {x // π x = s} :=
  (P.atPoint i s hi).toHomeomorphOfContinuousClosed (P.point_continuous i s hi)
    (P.point_continuous i s hi).isClosedMap

def change (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) : F ≃ₜ F :=
  (P.pointHomeomorph i s hi).trans (P.pointHomeomorph j s hj).symm

theorem same (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) (y : F) :
    (P.atPoint j s hj (P.change i j s hi hj y)).val = (P.atPoint i s hi y).val :=
  congrArg Subtype.val ((P.pointHomeomorph j s hj).apply_symm_apply (P.pointHomeomorph i s hi y))

theorem change_inside (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source)
    (d : Fin C.count) (y : F) (hd : P.change i j s hi hj y ∈ (C.patch d).chart.source) :
    (P.atPoint i s hi y).val ∈ (T.patch (P.patch j d)).chart.source := by
  rw [← P.same i j s hi hj y]
  exact P.point_inside j s hj d _ hd

theorem change_vertical (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source)
    (a d : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source)
    (hd : P.change i j s hi hj y ∈ (C.patch d).chart.source) :
    let c := (C.patch a).chart
    let e := (C.patch d).chart
    let t := T.baseChange (P.patch i a) (P.patch j d) (P.atPoint i s hi y).val
      (P.point_inside i s hi a y ha) (P.change_inside i j s hi hj d y hd)
    HasFDerivAt (e ∘ P.change i j s hi hj ∘ c.symm)
      (ContinuousLinearMap.snd ℝ B V |>.comp
        (t.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ B V))) (c y) := by
  intro c e t
  let p := (T.patch (P.patch i a)).chart
  let q := (T.patch (P.patch j d)).chart
  let x := (P.atPoint i s hi y).val
  let b := (A.patch i).chart s
  let k := P.change i j s hi hj
  have hp := P.point_inside i s hi a y ha
  have hq := P.change_inside i j s hi hj d y hd
  have ht : HasFDerivAt (q ∘ p.symm) t.toContinuousLinearMap (b,c y) := by
    have hq' : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × V) q (p.symm (p x)) := by
      rw [p.left_inv hp]
      exact T.chart_diff _ _ hq
    have h' := (mdifferentiableAt_iff_differentiableAt.mp
      (hq'.comp (p x) (T.inverse_diff _ _ (p.map_source hp)))).hasFDerivAt
    rw [← T.baseChange_eq _ _ _ hp hq, show p x = (b,c y) from P.point_product i s hi a y ha] at h'
    exact h'
  have h₀ : HasFDerivAt (fun z => (b,z)) (ContinuousLinearMap.inr ℝ B V) (c y) :=
    (hasFDerivAt_const b (c y)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (c y))
  apply ((hasFDerivAt_snd (𝕜 := ℝ)).comp (c y) (ht.comp (c y) h₀)).congr_of_eventuallyEq
  have hcont : Tendsto (k ∘ c.symm) (𝓝 (c y)) (𝓝 (k y)) := by
    have h := k.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source ha))
    simpa only [ContinuousAt,Function.comp_apply,c.left_inv ha] using h
  filter_upwards [c.open_target.mem_nhds (c.map_source ha),
    hcont.eventually (e.open_source.eventually_mem hd)] with z hz hdz
  have hx := P.point_product i s hi a _ (c.map_target hz)
  rw [c.right_inv hz] at hx
  have hr : p.symm (b,z) = (P.atPoint i s hi (c.symm z)).val := by
    rw [← hx]
    exact p.left_inv (P.point_inside i s hi a _ (c.map_target hz))
  change e (k (c.symm z)) = (q (p.symm (b,z))).2
  rw [hr, ← P.same i j s hi hj (c.symm z)]
  exact (congrArg Prod.snd (P.point_product j s hj d _ hdz)).symm

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ V]

theorem change_det (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source)
    (a d : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source)
    (hd : P.change i j s hi hj y ∈ (C.patch d).chart.source) :
    let c := (C.patch a).chart
    let e := (C.patch d).chart
    let t := T.baseChange (P.patch i a) (P.patch j d) (P.atPoint i s hi y).val
      (P.point_inside i s hi a y ha) (P.change_inside i j s hi hj d y hd)
    T.baseAbsDet t = A.baseAbsDet (A.baseChange i j s hi hj) *
      |(fderiv ℝ (e ∘ P.change i j s hi hj ∘ c.symm) (c y)).det| := by
  intro c e t
  have h := block_det t.toContinuousLinearMap (A.baseChange i j s hi hj).toContinuousLinearMap
    (P.change_fst i j s hi hj a d y _ ha hd (P.same i j s hi hj y)
      (P.change_inside i j s hi hj d y hd))
  rw [VolumeAtlas.baseAbsDet, PositiveBivector.change, LinearMap.det_toMatrix,
    VolumeAtlas.baseAbsDet, PositiveBivector.change, LinearMap.det_toMatrix,
    (P.change_vertical i j s hi hj a d y ha hd).fderiv, ← abs_mul]
  exact congrArg abs h

omit [CompactSpace F] [T2Space X] in
theorem relative_ratio (tj : T.JacobianLaw) (cj : C.JacobianLaw)
    (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (a d : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source)
    (hd : y ∈ (C.patch d).chart.source) :
    (C.patch d).jac y / (T.patch (P.patch i d)).jac (P.atPoint i s hi y).val =
      (C.patch a).jac y / (T.patch (P.patch i a)).jac (P.atPoint i s hi y).val := by
  have hp := P.point_inside i s hi a y ha
  have hq := P.point_inside i s hi d y hd
  rw [T.jac_baseChange tj _ _ _ hp hq, C.jac_baseChange cj a d y ha hd]
  have he : T.baseAbsDet (T.baseChange _ _ _ hp hq) =
      C.baseAbsDet (C.baseChange a d y ha hd) :=
    P.fiber_det i _ ((A.patch i).chart.map_source hi) a d y ha hd
  rw [he, mul_div_mul_right _ _ (C.baseAbsDet_pos _).ne']

def relative (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) (y : F) : ℝ :=
  let a := (C.covers y).choose
  (C.patch a).jac y / (T.patch (P.patch i a)).jac (P.atPoint i s hi y).val

omit [CompactSpace F] [T2Space X] [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
theorem relative_pos (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) (y : F) :
    0 < P.relative i s hi y :=
  div_pos ((C.patch _).positive _ (C.covers y).choose_spec)
    ((T.patch _).positive _ (P.point_inside i s hi _ _ (C.covers y).choose_spec))

variable (tj : T.JacobianLaw) (cj : C.JacobianLaw)
    (tr : ∀ p, ContinuousOn (T.patch p).jac (T.patch p).chart.source)
    (cr : ∀ a, ContinuousOn (C.patch a).jac (C.patch a).chart.source)

omit [CompactSpace F] [T2Space X] in
include tj cj in
theorem relative_eq (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source)
    (a : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source) :
    P.relative i s hi y =
      (C.patch a).jac y / (T.patch (P.patch i a)).jac (P.atPoint i s hi y).val :=
  P.relative_ratio tj cj i s hi a _ y ha (C.covers y).choose_spec

omit [CompactSpace F] [T2Space X] in
include tj cj tr cr in
theorem relative_continuous (i : Fin A.count) (s : S) (hi : s ∈ (A.patch i).chart.source) :
    Continuous (P.relative i s hi) := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨a,ha⟩ := C.covers y
  have hp := P.point_inside i s hi a y ha
  have h := (cr a).continuousAt ((C.patch a).chart.open_source.mem_nhds ha)
  have h' := (tr (P.patch i a)).continuousAt ((T.patch _).chart.open_source.mem_nhds hp)
  have h'' : ContinuousAt (fun z => (P.atPoint i s hi z).val) y :=
    (P.point_continuous i s hi).subtype_val.continuousAt
  apply (h.div (h'.comp (f := fun z => (P.atPoint i s hi z).val) h'')
    ((T.patch _).positive _ hp).ne').congr_of_eventuallyEq
  exact ((C.patch a).chart.open_source.eventually_mem ha).mono (P.relative_eq tj cj i s hi a)

def weight (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) (y : F) : NNReal :=
  ⟨P.relative i s hi y /
    (A.baseAbsDet (A.baseChange i j s hi hj) * P.relative j s hj (P.change i j s hi hj y)),
    (div_pos (P.relative_pos _ _ _ _) (mul_pos (A.baseAbsDet_pos _) (P.relative_pos _ _ _ _))).le⟩

include tj cj tr cr in
theorem weight_continuous (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source) :
    Continuous (P.weight i j s hi hj) :=
  ((P.relative_continuous tj cj tr cr i s hi).div
    (continuous_const.mul ((P.relative_continuous tj cj tr cr j s hj).comp
      (P.change i j s hi hj).continuous))
    (fun _ => (mul_pos (A.baseAbsDet_pos _) (P.relative_pos _ _ _ _)).ne')).subtype_mk _

include tj cj in
theorem weight_product (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source)
    (a d : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source)
    (hd : P.change i j s hi hj y ∈ (C.patch d).chart.source) :
    let x := (P.atPoint i s hi y).val
    A.baseAbsDet (A.baseChange i j s hi hj) * (P.weight i j s hi hj y : ℝ) *
      (C.patch d).jac (P.change i j s hi hj y) * (T.patch (P.patch i a)).jac x =
      (C.patch a).jac y * (T.patch (P.patch j d)).jac x := by
  have hw : (P.weight i j s hi hj y : ℝ) = P.relative i s hi y /
      (A.baseAbsDet (A.baseChange i j s hi hj) * P.relative j s hj (P.change i j s hi hj y)) := rfl
  rw [hw, P.relative_eq tj cj i s hi a y ha, P.relative_eq tj cj j s hj d _ hd,
    P.same i j s hi hj y]
  have h₁ := (T.patch _).positive _ (P.point_inside i s hi a y ha)
  have h₂ := (T.patch _).positive _ (P.change_inside i j s hi hj d y hd)
  have h₃ := (C.patch d).positive _ hd
  have h₄ := A.baseAbsDet_pos (A.baseChange i j s hi hj)
  field_simp

include tj cj in
theorem weight_jacobian (i j : Fin A.count) (s : S)
    (hi : s ∈ (A.patch i).chart.source) (hj : s ∈ (A.patch j).chart.source)
    (a d : Fin C.count) (y : F) (ha : y ∈ (C.patch a).chart.source)
    (hd : P.change i j s hi hj y ∈ (C.patch d).chart.source) :
    let k := P.change i j s hi hj
    let c := (C.patch a).chart
    let e := (C.patch d).chart
    (P.weight i j s hi hj y : ℝ) * (C.patch d).jac (k y) =
      (C.patch a).jac y * |(fderiv ℝ (e ∘ k ∘ c.symm) (c y)).det| := by
  intro k c e
  have hp := P.point_inside i s hi a y ha
  have hq := P.change_inside i j s hi hj d y hd
  have h := P.weight_product tj cj i j s hi hj a d y ha hd
  dsimp only at h
  rw [T.jac_baseChange tj _ _ _ hp hq, P.change_det i j s hi hj a d y ha hd] at h
  apply mul_left_cancel₀ (A.baseAbsDet_pos (A.baseChange i j s hi hj)).ne'
  apply mul_right_cancel₀ ((T.patch _).positive _ hp).ne'
  dsimp [k,c,e]
  linear_combination h

end ProductCharts
end NonlinearBKNMorphism.Bochner
