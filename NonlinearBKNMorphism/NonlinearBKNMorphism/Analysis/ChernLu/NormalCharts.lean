import NonlinearBKNMorphism.Analysis.ChernLu.NormalSection

/-!
# From normal frames of the two metrics to a Schwarz atlas

A single family of normal frames of T*S and TY works simultaneously
for every holomorphic section. Its local readout is holomorphic on an
open neighborhood even though the specified inverse branches are only
assumed differentiable at their centers.
-/

noncomputable section
namespace NonlinearBKNMorphism.ChernLu.Normal

open Complex Filter Bochner Schwarz NonlinearHodge.PaperGeometry Sections
open scoped Manifold Topology ContDiff ComplexConjugate
universe u v w

section Chart

variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [ChartedSpace B S]

omit [NormedSpace ℂ B] in
theorem near_center (s : S) :
    Tendsto (chartAt B s).symm (𝓝 (chartAt B s s)) (𝓝 s) := by
  let c := chartAt B s
  have hs : s ∈ c.source := mem_chart_source B s
  simpa only [c.left_inv hs] using (c.continuousAt_symm (c.map_source hs)).tendsto

omit [NormedSpace ℂ B] in
theorem in_target (s : S) : ∀ᶠ x in 𝓝 (chartAt B s s), x ∈ (chartAt B s).target :=
  (chartAt B s).open_target.mem_nhds ((chartAt B s).map_source (mem_chart_source B s))

theorem chart_hol [IsManifold 𝓘(ℂ,B) 1 S] (s : S) {t : S}
    (ht : t ∈ (chartAt B s).source) :
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) (chartAt B s) t :=
  (contMDiffOn_chart.contMDiffAt ((chartAt B s).open_source.mem_nhds ht)).mdifferentiableAt
    one_ne_zero

theorem symm_hol [IsManifold 𝓘(ℂ,B) 1 S] (s : S) {x : B}
    (hx : x ∈ (chartAt B s).target) :
    MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,B) (chartAt B s).symm x :=
  (contMDiffOn_chart_symm.contMDiffAt ((chartAt B s).open_target.mem_nhds hx)).mdifferentiableAt
    one_ne_zero

def chartD (s t : S) : B →L[ℂ] B :=
  mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B) (chartAt B s) t

end Chart

abbrev Index (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B] :=
  Fin (Module.finrank ℂ B)

section Frames
variable {B S : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [FiniteDimensional ℂ B] [TopologicalSpace S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)

/-- Local tangent bases dual to normal holomorphic cotangent frames.
The matrix H is the cotangent Gram matrix in this frame. -/
structure BaseFrame where
  e : S → Index B → B → B
  H : S → Index B → Index B → B → ℂ
  center : ∀ s i, e s i (chartAt B s s) = unitaryFrame Ω hΩ s i
  hol : ∀ s i, ContDiffAt ℂ 2 (e s i) (chartAt B s s)
  gram : ∀ s, ∀ᶠ x in 𝓝 (chartAt B s s),
    let t := (chartAt B s).symm x
    ∃ L : Index B → Index B → ℂ,
      (∀ i, chartD s t (unitaryFrame Ω hΩ t i) = ∑ j, L i j • e s j x) ∧
      (∀ j k, H s j k x = ∑ i, conj (L i j) * L i k)
  smooth : ∀ s j k, ContDiffAt ℝ 2 (H s j k) (chartAt B s s)
  value : ∀ s j, H s j j (chartAt B s s) = 1
  orthogonal : ∀ s j k, j ≠ k → H s j k (chartAt B s s) = 0
  flat : ∀ s j k, fderiv ℝ (H s j k) (chartAt B s s) = 0

def position (s t : S) : Model B := unitary Ω hΩ s (chartAt B s t)

def tangentChange (Q : Model B → Model B →L[ℂ] Model B) (s t : S) : B →L[ℂ] Model B :=
  (Q (position Ω hΩ s t)).comp
    ((unitary Ω hΩ s).toContinuousLinearMap.comp (chartD s t))

/-- A normal holomorphic tangent frame. Q takes the chart coordinates
of a tangent vector to its frame coordinates. G is its metric matrix. -/
structure FiberFrame where
  Q : S → Model B → Model B →L[ℂ] Model B
  G : S → Model B → Model B →L[ℝ] Model B
  center : ∀ s, Q s (position Ω hΩ s s) = ContinuousLinearMap.id ℂ _
  hol : ∀ s, ContDiffAt ℂ 2 (Q s) (position Ω hΩ s s)
  normal : ∀ s, NormalAt (G s) (position Ω hΩ s s)
  gram : ∀ s, ∀ᶠ t in 𝓝 s, ∀ v w : B,
    let F := tangentChange Ω hΩ (Q s) s t
    inner ℂ (G s (position Ω hΩ s t) (F v)) (F w) =
      inner ℂ (unitary Ω hΩ t v) (unitary Ω hΩ t w)

def BaseFrame.cotangent (b : BaseFrame Ω hΩ) (s : S) (j k : Index B) : ℂ :=
  ∑ i, plane (b.H s j k) (chartAt B s s) (unitaryFrame Ω hΩ s i)

def FiberFrame.curvature (g : FiberFrame Ω hΩ) (s : S) : Model B → Model B → ℝ :=
  fiberTerm (g.G s) (position Ω hΩ s s)

end Frames

section Gram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The metric pairing implies that the coordinate map is invertible. -/
private theorem gram_equiv (G : V →L[ℝ] V) (F : V →ₗ[ℂ] V)
    (h : ∀ v w, inner ℂ (G (F v)) (F w) = inner ℂ v w) :
    ∃ R : V ≃ₗ[ℂ] V, (∀ a b, inner ℂ (G a) b = inner ℂ (R a) (R b)) ∧
      ∀ v, R (F v) = v := by
  have hi : Function.Injective F := by
    intro v w h'
    have he := h (v-w) (v-w)
    rw [map_sub, h', sub_self, map_zero, inner_zero_left] at he
    exact sub_eq_zero.mp (inner_self_eq_zero.mp he.symm)
  let e := LinearEquiv.ofBijective F ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨e.symm,?_,e.symm_apply_apply⟩
  intro a b
  have he : inner ℂ (G (e (e.symm a))) (e (e.symm b)) =
      inner ℂ (e.symm a) (e.symm b) := h _ _
  rwa [e.apply_symm_apply, e.apply_symm_apply] at he

/-- Two complex linear coordinate expressions with the same quadratic
form differ by a unitary endomorphism of the model. -/
private theorem isometry_of_square (L : V →ₗ[ℂ] V) (h : ∀ v, ‖L v‖ ^ 2 = ‖v‖ ^ 2) :
    ∃ R : V ≃ₗ[ℂ] V, (∀ a b, inner ℂ (R a) (R b) = inner ℂ a b) ∧ ∀ v, R v = L v := by
  let e : V →ₗᵢ[ℂ] V :=
    { toLinearMap := L
      norm_map' := fun v => by
        have hh := h v
        nlinarith [norm_nonneg (L v), norm_nonneg v] }
  exact ⟨(e.toLinearIsometryEquiv rfl).toLinearEquiv, e.inner_map_map, fun _ => rfl⟩

end Gram

variable {Γ : Type*} [Group Γ] {P Y : ComplexManifold.{u}}
    [MulAction Γ P.carrier] [MulAction Γ Y.carrier] {X : Type v} {S : Type w} {f : X → S}
    (A : Suspension Γ P Y f)
    {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace X] [ChartedSpace (B × V) X]
    [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X]
    [IsManifold 𝓘(ℝ,B × V) ∞ X]

variable (H : RealConnection B V f) (C : A.Charts B V) (hH : A.Parallel H)
    (u : Suspension.HolomorphicSections B V f)
    (Ω : Subfibrations.TwoForm B S) (hΩ : Subfibrations.Hermitian (baseComplex B S) Ω)
    (η : Subfibrations.TwoForm Y.model Y.carrier)
    (hη : Subfibrations.Hermitian (baseComplex Y.model Y.carrier) η)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include C in
theorem sheet_near (p : P.carrier) :
    ∀ᶠ t in 𝓝 (A.π p), ∃ q, A.π q = t ∧ sheet A u p =ᶠ[𝓝 t] sheet A u q := by
  have h (q : P.carrier) : Tendsto (C.branch q) (𝓝 (A.π q)) (𝓝 q) := by
    simpa only [C.center] using (C.local_inverse q).continuousAt.tendsto
  filter_upwards [(h p).eventually (A.inverse p).eventually_nhds, C.right p] with t ht ht'
  let q := C.branch p t
  have he : A.π q = t := ht'
  refine ⟨q,he,?_⟩
  rw [← he]
  filter_upwards [(h q).eventually ht, (h q).eventually (A.inverse q),
    C.right q] with s h₁ h₂ hs
  let r := C.branch q s
  let y := A.read r (u.val.map s)
  have hr : A.display r y = u.val.map s :=
    A.display_read r _ ((u.val.right s).trans hs.symm)
  change A.read p (u.val.map s) = A.read q (u.val.map s)
  rw [← hr, h₁ y, h₂ y]

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include C in
theorem sheet_hol_near (p : P.carrier) :
    ∀ᶠ t in 𝓝 (A.π p), MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,Y.model) (sheet A u p) t := by
  filter_upwards [sheet_near A C u p] with t ht
  obtain ⟨q,rfl,h⟩ := ht
  exact (sheet_hol A C u q).congr_of_eventuallyEq h

omit [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include C in
theorem coordinate_hol (p : P.carrier) (n : ℕ∞ω) :
    ContDiffAt ℂ n (coordinate A u η hη p) (chartAt B (A.π p) (A.π p)) := by
  let s := A.π p
  let y := sheet A u p s
  have ht := near_center (B := B) s
  have hu := (sheet_hol A C u p).continuousAt.tendsto.comp ht
  have hd : ∀ᶠ x in 𝓝 (chartAt B s s), DifferentiableAt ℂ (coordinate A u η hη p) x := by
    filter_upwards [ht.eventually (sheet_hol_near A C u p), in_target (B := B) s,
      hu.eventually ((chartAt Y.model y).open_source.mem_nhds (mem_chart_source _ y))]
      with x hx hx' hy
    exact (unitary η hη y).differentiableAt.comp x
      (mdifferentiableAt_iff_differentiableAt.mp
        ((chart_hol y hy).comp x (hx.comp x (symm_hol s hx'))))
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hd
  have ha := MultiComplexRegularity.differentiableOn_analyticOnNhd ho
    (show DifferentiableOn ℂ (coordinate A u η hη p) U from
      fun x h => (show DifferentiableAt ℂ _ _ from hU h).differentiableWithinAt)
  exact (ha _ hx).contDiffAt

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem coordinate_chain (p : P.carrier)
    {x : B} (hx : x ∈ (chartAt B (A.π p)).target)
    (ht : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,Y.model)
      (sheet A u p) ((chartAt B (A.π p)).symm x))
    (hy : sheet A u p ((chartAt B (A.π p)).symm x) ∈
      (chartAt Y.model (sheet A u p (A.π p))).source) (b : B) :
    let s := A.π p
    let y := sheet A u p s
    let t := (chartAt B s).symm x
    fderiv ℂ (coordinate A u η hη p) x (chartD (B := B) s t b) =
      unitary η hη y (chartD (B := Y.model) y (sheet A u p t)
        (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,Y.model) (sheet A u p) t b)) := by
  intro s y t
  let c := chartAt B s
  let g := sheet A u p
  let w := chartAt Y.model y ∘ g ∘ c.symm
  have hc : t ∈ c.source := c.map_target hx
  have hw : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,Y.model) w x :=
    (chart_hol y hy).comp x (ht.comp x (symm_hol s hx))
  have hwt : MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,Y.model) w (c t) := by
    rw [show c t = x from c.right_inv hx]
    exact hw
  have he : w ∘ c =ᶠ[𝓝 t] chartAt Y.model y ∘ g := by
    filter_upwards [c.open_source.mem_nhds hc] with q hq
    exact congrArg (fun r => chartAt Y.model y (g r)) (c.left_inv hq)
  have e := he.mfderiv_eq (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,Y.model))
  rw [mfderiv_comp _ hwt (chart_hol s hc), mfderiv_comp _ (chart_hol y hy) ht] at e
  have eq : fderiv ℂ w (c t) (chartD (B := B) s t b) =
      chartD (B := Y.model) y (g t) (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,Y.model) g t b) := by
    rw [mfderiv_eq_fderiv (f := w)] at e
    exact DFunLike.congr_fun e b
  rw [show c t = x from c.right_inv hx] at eq
  change fderiv ℂ (unitary η hη y ∘ w) x _ = _
  rw [((unitary η hη y).hasFDerivAt.comp x
    (mdifferentiableAt_iff_differentiableAt.mp hw).hasFDerivAt).fderiv]
  exact congrArg (unitary η hη y) eq

variable (b : BaseFrame Ω hΩ) (g : FiberFrame η hη)

def onFiber (p : P.carrier) := sheet A u p (A.π p)

omit [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem coordinate_center (p : P.carrier) :
    coordinate A u η hη p (chartAt B (A.π p) (A.π p)) =
      position η hη (onFiber A u p) (onFiber A u p) := by
  unfold coordinate
  simp only [Function.comp_apply, (chartAt B (A.π p)).left_inv (mem_chart_source B (A.π p))]
  rfl

/-- The local coefficients are formed by applying the differential
to a holomorphic tangent frame and changing fiber coordinates. -/
def coefficients (s : S) (p : P.carrier) (j : Index B) (x : B) : Model Y.model :=
  let φ := coordinate A u η hη p
  g.Q (onFiber A u p) (φ x) (fderiv ℂ φ x (b.e s j x))

def localData (C : A.Charts B V) (s : S) (p : P.carrier) (h : A.π p = s) :
    Metric (Index B) (Model Y.model) (chartAt B s s) where
  u := coordinate A u η hη p
  a := coefficients A u Ω hΩ η hη b g s p
  H := b.H s
  G := g.G (onFiber A u p)
  hol := by subst s; exact coordinate_hol A C u η hη p _
  sectionHol := by
    subst s
    intro j
    have hq := g.hol (onFiber A u p)
    rw [← coordinate_center A u η hη p] at hq
    exact (hq.comp _ (coordinate_hol A C u η hη p 2)).clm_apply
      (((coordinate_hol A C u η hη p 3).fderiv_right (by norm_num)).clm_apply (b.hol _ j))
  smooth := b.smooth s
  value := b.value s
  orthogonal := b.orthogonal s
  flat := b.flat s
  normal := by
    subst s
    rw [coordinate_center]
    exact g.normal _

omit [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
include C in
theorem coefficients_center (s : S) (p : P.carrier) (h : A.π p = s) (i : Index B) :
    coefficients A u Ω hΩ η hη b g s p i (chartAt B s s) =
      dir (coordinate A u η hη p) (unitaryFrame Ω hΩ s i) (chartAt B s s) := by
  subst s
  have hd := (coordinate_hol A C u η hη p 1).differentiableAt one_ne_zero
  simp only [coefficients, coordinate_center, g.center, b.center, dir,
    (hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

include C hH in
theorem coefficients_lift (s : S) (p : P.carrier) (h : A.π p = s) (i : Index B) :
    coefficients A u Ω hΩ η hη b g s p i (chartAt B s s) =
      unitary η hη (onFiber A u p) (A.column H u.val p (unitaryFrame Ω hΩ s i)) := by
  subst s
  rw [coefficients_center A C u Ω hΩ η hη b g _ _ rfl]
  exact coordinate_derivative A H C hH u η hη p _

variable [ContinuousConstSMul Γ P.carrier] (hi : Isometric Γ Y η)

include C hH hi in
theorem lift_isometry (p q : P.carrier) (h : A.π p = A.π q) :
    ∃ R : Model Y.model ≃ₗ[ℂ] Model Y.model,
      (∀ a b, inner ℂ (R a) (R b) = inner ℂ a b) ∧
      ∀ v, R (unitary η hη (onFiber A u p) (A.column H u.val p v)) =
        unitary η hη (onFiber A u q) (A.column H u.val q v) := by
  obtain ⟨γ,rfl⟩ := A.transitive p q h
  let y := onFiber A u p
  let z := onFiber A u (γ • p)
  let U := unitary η hη y
  let D : Y.model →L[ℂ] Y.model :=
    mfderiv 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (fun q : Y.carrier => γ • q) y
  let L := (unitary η hη z).toLinearEquiv.toLinearMap.comp
    (D.toLinearMap.comp U.symm.toLinearEquiv.toLinearMap)
  have he : z = γ • y := (A.holomorphicEquiv C u).property γ p
  have hn (v : Model Y.model) : ‖L v‖ ^ 2 = ‖v‖ ^ 2 := by
    obtain ⟨w,rfl⟩ := U.surjective v
    change ‖unitary η hη z (D (U.symm (U w)))‖ ^ 2 = ‖unitary η hη y w‖ ^ 2
    rw [U.symm_apply_apply, he, unitary_norm, unitary_norm]
    exact hi.metric γ y w
  obtain ⟨R,hR,hv⟩ := isometry_of_square L hn
  refine ⟨R,hR,fun v => ?_⟩
  rw [hv, column_equivariant A H C hH u η hi γ p v]
  exact congrArg (fun w => unitary η hη z (D w)) (U.symm_apply_apply _)

omit [ContinuousConstSMul Γ P.carrier] [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
    [IsManifold 𝓘(ℂ,B) 1 S] [IsManifold 𝓘(ℂ,B × V) 1 X] [IsManifold 𝓘(ℝ,B × V) ∞ X] in
theorem fiber_change (y : Y.carrier) :
    ∀ᶠ t in 𝓝 y, ∃ R : Model Y.model ≃ₗ[ℂ] Model Y.model,
      (∀ a b, inner ℂ (g.G y (position η hη y t) a) b = inner ℂ (R a) (R b)) ∧
      ∀ v, R (tangentChange η hη (g.Q y) y t v) = unitary η hη t v := by
  filter_upwards [g.gram y] with t ht
  let U := unitary η hη t
  let F := tangentChange η hη (g.Q y) y t
  let L := F.toLinearMap.comp U.symm.toLinearEquiv.toLinearMap
  have he (v w) : inner ℂ (g.G y (position η hη y t) (L v)) (L w) = inner ℂ v w := by
    refine (ht (U.symm v) (U.symm w)).trans ?_
    change inner ℂ (U (U.symm v)) (U (U.symm w)) = _
    rw [U.apply_symm_apply, U.apply_symm_apply]
  obtain ⟨R,hR,hv⟩ := gram_equiv _ L he
  refine ⟨R,hR,fun v => ?_⟩
  have h := hv (U v)
  change R (F (U.symm (U v))) = _ at h
  rwa [U.symm_apply_apply] at h

omit [ContinuousConstSMul Γ P.carrier] in
include C hH in
theorem coefficients_near (p : P.carrier) :
    let s := A.π p
    let y := onFiber A u p
    let φ := coordinate A u η hη p
    ∀ᶠ x in 𝓝 (chartAt B s s),
      let t := (chartAt B s).symm x
      ∃ q, A.π q = t ∧ ∃ R : Model Y.model ≃ₗ[ℂ] Model Y.model,
        (∀ a b, inner ℂ (g.G y (φ x) a) b = inner ℂ (R a) (R b)) ∧
        ∀ v, R (g.Q y (φ x) (fderiv ℂ φ x (chartD (B := B) s t v))) =
          unitary η hη (onFiber A u q) (A.column H u.val q v) := by
  intro s y φ
  have ht := near_center (B := B) s
  have hu := (sheet_hol A C u p).continuousAt.tendsto.comp ht
  filter_upwards [in_target (B := B) s, ht.eventually (sheet_near A C u p),
    ht.eventually (sheet_hol_near A C u p),
    hu.eventually ((chartAt Y.model y).open_source.mem_nhds (mem_chart_source _ y)),
    hu.eventually (fiber_change η hη g y)] with x hx hq hd hy hg
  intro t
  obtain ⟨q,eq,hq⟩ := hq
  obtain ⟨R,hR,hr⟩ := hg
  refine ⟨q,eq,R,hR,fun v => ?_⟩
  have hc : fderiv ℂ φ x (chartD (B := B) s t v) = unitary η hη y
      (chartD (B := Y.model) y (sheet A u p t)
        (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,Y.model) (sheet A u p) t v)) :=
    coordinate_chain A u η hη p hx hd hy v
  rw [hc]
  refine (hr (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,Y.model) (sheet A u p) t v)).trans ?_
  have h₁ : sheet A u p t = onFiber A u q := by
    unfold onFiber
    rw [eq]
    exact hq.self_of_nhds
  have h₂ : (show B →L[ℂ] Y.model from
      mfderiv 𝓘(ℂ,B) 𝓘(ℂ,Y.model) (sheet A u p) t) v = A.column H u.val q v := by
    have eq' : A.π q = t := eq
    rw [← sheet_derivative A H C hH u q v]
    have e := hq.mfderiv_eq (I := 𝓘(ℂ,B)) (I' := 𝓘(ℂ,Y.model))
    rw [eq']
    exact DFunLike.congr_fun e v
  change unitary η hη (sheet A u p t) _ = _
  rw [h₁]
  exact congrArg (unitary η hη (onFiber A u q)) h₂

include C hH hi in
theorem overlap (s : S) (p : P.carrier) (h : A.π p = s) :
    ∀ᶠ x in 𝓝 (chartAt B s s),
      let t := (chartAt B s).symm x
      ∀ r, A.π r = t → Nonempty (Realizes
        (localData A u Ω hΩ η hη b g C s p h) x
        (fun i => coefficients A u Ω hΩ η hη b g t r i (chartAt B t t))) := by
  subst s
  filter_upwards [b.gram (A.π p), coefficients_near A H C hH u η hη g p] with x hb hg
  intro t r e
  obtain ⟨L,hL,hb⟩ := hb
  obtain ⟨q,hq,R,hR,hr⟩ := hg
  obtain ⟨D,hD,hd⟩ := lift_isometry A H C hH u η hη hi q r (hq.trans e.symm)
  refine ⟨⟨L,R.trans D,hb,fun v w => (hR v w).trans (hD _ _).symm,fun i => ?_⟩⟩
  rw [coefficients_lift A H C hH u Ω hΩ η hη b g t r e i, ← hd, ← hr]
  rw [hL]
  simp only [map_sum, map_smul]
  rfl

/-- From the two families of normal frames and the suspension itself,
with no section-dependent local identifications as input. -/
def sectionAtlas (hH : A.Parallel H) (hi : Isometric Γ Y η) :
    Atlas (unitaryFrame Ω hΩ) (Model Y.model) where
  localMetric s := localData A u Ω hΩ η hη b g C s (A.onto s).choose (A.onto s).choose_spec
  columns s i := (coefficients_center A C u Ω hΩ η hη b g s _ (A.onto s).choose_spec i).symm
  transition s := by
    filter_upwards [overlap A H C hH u Ω hΩ η hη b g hi s _
      (A.onto s).choose_spec] with x hx
    let t := (chartAt B s).symm x
    exact hx _ (A.onto t).choose_spec

theorem sectionAtlas_expresses (hH : A.Parallel H) (hi : Isometric Γ Y η) :
    Expresses A u Ω hΩ η hη (sectionAtlas A H C u Ω hΩ η hη b g hH hi) :=
  fun s => ⟨_, (A.onto s).choose_spec, EventuallyEq.rfl⟩

theorem sectionAtlas_curvature (hH : A.Parallel H) (hi : Isometric Γ Y η) (s : S) :
    (sectionAtlas A H C u Ω hΩ η hη b g hH hi).fiber s =
      FiberFrame.curvature η hη g (onFiber A u (A.onto s).choose) := by
  have he (p : P.carrier) (hp : A.π p = s) :
      coordinate A u η hη p (chartAt B s s) =
      position η hη (onFiber A u p) (onFiber A u p) := by
    subst s
    exact coordinate_center _ _ _ _ _
  let p := (A.onto s).choose
  change fiberTerm (g.G (onFiber A u p)) (coordinate A u η hη p (chartAt B s s)) = _
  rw [he p (A.onto s).choose_spec]
  rfl

variable {μ κ : ℝ}

include C hH hi in
/-- Theorem 3.19 with curvature tested just once on the base and
the fiber. The conclusions use the actual vertical differential. -/
theorem schwarz_of_metrics (hM : CompactSpace S ∨ Schwarz.OmoriYau (unitaryFrame Ω hΩ))
    (hm : 0 ≤ μ) (hb : ∀ s, Frame.LowerBound (BaseFrame.cotangent Ω hΩ b s) (-μ))
    (hk : 0 < κ)
    (hc : ∀ y r v, κ * ‖r‖ ^ 2 * ‖v‖ ^ 2 ≤ FiberFrame.curvature η hη g y r v) :
    (∀ p : P.carrier, (∑ i, pull A H u η p (unitaryFrame Ω hΩ (A.π p) i)) ≤ κ⁻¹ * μ ∧
      ∀ v : B, 0 ≤ pull A H u η p v ∧
        pull A H u η p v ≤ κ⁻¹ * μ * Coupling.Global.val Ω (A.π p) ![v,I • v]) ∧
      (μ = 0 → IsFlat u.val H) := by
  refine relative_schwarz A H C hH u Ω hΩ η hη hi
    (sectionAtlas_expresses A H C u Ω hΩ η hη b g hH hi) hM hm hb hk ?_
  intro s r v
  rw [sectionAtlas_curvature]
  exact hc _ _ _

variable (T : Y.carrier → KahlerTensor (Model Y.model))
    (hT : ∀ y r v, FiberFrame.curvature η hη g y r v = 2 * (T y).K r v)
    (hM : CompactSpace S)
    (hm : 0 ≤ μ) (hb : ∀ s, Frame.LowerBound (BaseFrame.cotangent Ω hΩ b s) μ)
    (hk : 0 ≤ κ) (hc : ∀ y r, κ * ‖r‖ ^ 4 ≤ (T y).K r r)
    (hpos : 0 < μ + κ)

include C hH hi hT hM hm hb hk hc hpos in
/-- Corollary 3.22 under the sectional curvature bound on the fiber. -/
theorem flat_of_metrics : IsFlat u.val H := by
  refine relative_flat A H C hH u Ω hΩ η hη
    (sectionAtlas_expresses A H C u Ω hΩ η hη b g hH hi) hM
    (fun s => T (onFiber A u (A.onto s).choose)) ?_ hm hb hk (fun _ => hc _) hpos
  intro s r v
  rw [sectionAtlas_curvature]
  exact hT _ _ _

variable [PreconnectedSpace P.carrier]

include C hH hi hT hM hm hb hk hc hpos in
/-- A common fixed point is necessary and sufficient for a section. -/
theorem section_iff_fixed (p₀ : P.carrier) :
    Nonempty (Suspension.HolomorphicSections B V f) ↔ Nonempty (MulAction.fixedPoints Γ Y.carrier) := by
  let e := A.flatSectionsEquivFixed H C hH p₀
  exact ⟨fun ⟨s⟩ => ⟨e ⟨s,flat_of_metrics A H C hH s Ω hΩ η hη b g hi T hT hM hm hb hk hc hpos⟩⟩,
    fun ⟨y⟩ => ⟨(e.symm y).val⟩⟩

/-- Evaluation at a lift is the actual bijection of Corollary 3.22,
for one pair of metrics independent of the section. -/
def metricFixedPoints (hH : A.Parallel H) (hi : Isometric Γ Y η)
    (T : Y.carrier → KahlerTensor (Model Y.model))
    (hT : ∀ y r v, FiberFrame.curvature η hη g y r v = 2 * (T y).K r v)
    (hM : CompactSpace S)
    (hm : 0 ≤ μ) (hb : ∀ s, Frame.LowerBound (BaseFrame.cotangent Ω hΩ b s) μ)
    (hk : 0 ≤ κ) (hc : ∀ y r, κ * ‖r‖ ^ 4 ≤ (T y).K r r)
    (hpos : 0 < μ + κ) (p₀ : P.carrier) :
    Suspension.HolomorphicSections B V f ≃ MulAction.fixedPoints Γ Y.carrier :=
  fixedPoints A H C Ω hΩ η hη hH hM hm hk hpos (fun s =>
    ⟨_,fun t => T (onFiber A s (A.onto t).choose),
      sectionAtlas_expresses A H C s Ω hΩ η hη b g hH hi, hb,
      fun t r v => by rw [sectionAtlas_curvature]; exact hT _ _ _, fun _ => hc _⟩) p₀

theorem metricFixedPoints_apply (p₀ : P.carrier) :
    (metricFixedPoints A H C Ω hΩ η hη b g hH hi T hT hM hm hb hk hc hpos p₀ u).val =
      A.read p₀ (u.val.map (A.π p₀)) := rfl

theorem metricFixedPoints_symm_apply (y : MulAction.fixedPoints Γ Y.carrier) (p₀ p : P.carrier) :
    ((metricFixedPoints A H C Ω hΩ η hη b g hH hi T hT hM hm hb hk hc hpos p₀).symm y).val.map
      (A.π p) = A.display p y.val :=
  A.descend_apply ⟨fun _ => y.val,fun γ _ => (y.property γ).symm⟩ p

end NonlinearBKNMorphism.ChernLu.Normal

