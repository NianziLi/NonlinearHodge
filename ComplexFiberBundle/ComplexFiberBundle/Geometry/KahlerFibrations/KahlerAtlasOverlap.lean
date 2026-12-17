import ComplexFiberBundle.Geometry.KahlerFibrations.KahlerCoordinateChange
import ComplexFiberBundle.Geometry.AdaptedFrames.AdaptedTensorCoordinates
import ComplexFiberBundle.Geometry.AdaptedFrames.AtlasTransitionDerivative
import ComplexFiberBundle.Analysis.ComplexAnalysis.MultiComplexJacobian

/-! # Parallel vertical fields in actual adapted charts -/

noncomputable section

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas

open CoverDolbeault RelativeSymplectic KahlerParallel

universe u

variable {X S E B V ι : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} (k : Atlas (E := E) (B := B) f U V)

local notation "Vert" => TangentSequence.Vertical (E := E) (B := B) f

/-- The actual fiber coordinate change obtained by fixing the source
base coordinate in a transition of the adapted atlas. -/
def fiberTransition (i j : ι) (s : B) (z : V) : V :=
  (k.chart j ((k.chart i).symm (s,z))).2

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem inverse_overlap_germ {i j : ι} (x : U.U i) (hx : x.val ∈ U.U j) :
    ∀ᶠ z in 𝓝 (k.chart i x.val).2, ((k.chart i x.val).1,z) ∈ (k.chart i).target ∧
      (k.chart i).symm ((k.chart i x.val).1,z) ∈ U.U j := by
  let p := k.chart i x.val
  have hs : x.val ∈ (k.chart i).source := (k.source i).symm ▸ x.property
  have ht := (k.chart i).map_source hs
  have hy : (k.chart i).symm p ∈ U.U j := by
    rwa [(k.chart i).left_inv hs]
  have hg : ∀ᶠ q in 𝓝 p, (k.chart i).symm q ∈ U.U j :=
    ((k.chart i).symm.continuousAt ht).tendsto ((U.U j).isOpen.mem_nhds hy)
  have h := inter_mem ((k.chart i).open_target.mem_nhds ht) hg
  exact (continuous_const.prodMk continuous_id : Continuous (fun z : V => (p.1,z))).continuousAt
    |>.tendsto h

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem fiberTransition_hasFDerivAt (hinv : k.InverseHolomorphic) {i j : ι}
    (x : U.U i) (hx : x.val ∈ U.U j) :
    HasFDerivAt (k.fiberTransition i j (k.chart i x.val).1)
      ((ContinuousLinearMap.snd ℂ B V).comp
        ((k.totalD j ⟨x.val,hx⟩).toContinuousLinearMap.comp
          ((k.totalD i x).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ B V))))
      (k.chart i x.val).2 := by
  let p := k.chart i x.val
  have h := (k.transition_derivative hinv i j x hx).snd.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2)
  exact h

/-- The derivative of the actual coordinate change is the composition
of the two trivializations of the same vertical tangent. -/
theorem fiberTransition_fderiv_apply (hinv : k.InverseHolomorphic) {i j : ι}
    (x : U.U i) (hx : x.val ∈ U.U j) (w : Vert x.val) :
    fderiv ℝ (k.fiberTransition i j (k.chart i x.val).1) (k.chart i x.val).2
        (k.verticalFiberCoord i x w) = k.verticalFiberCoord j ⟨x.val,hx⟩ w := by
  have d := ((k.fiberTransition_hasFDerivAt hinv x hx).restrictScalars ℝ).fderiv
  rw [d]
  change (k.totalD j ⟨x.val,hx⟩ ((k.totalD i x).symm (0,(k.totalD i x w.val).2))).2 =
    (k.totalD j ⟨x.val,hx⟩ w.val).2
  have eq : (0,(k.totalD i x w.val).2) = k.totalD i x w.val := by
    apply Prod.ext
    · change (0 : B) = (k.totalD i x w.val).1
      erw [k.base_block, w.property, map_zero]
    · rfl
  erw [eq, ContinuousLinearEquiv.symm_apply_apply]

/-- The real derivative of the fiber transition is invertible. -/
theorem fiberTransition_bijective (hinv : k.InverseHolomorphic) {i j : ι}
    (x : U.U i) (hx : x.val ∈ U.U j) :
    Function.Bijective (fderiv ℝ (k.fiberTransition i j (k.chart i x.val).1) (k.chart i x.val).2) := by
  have eq : ⇑(fderiv ℝ (k.fiberTransition i j (k.chart i x.val).1) (k.chart i x.val).2) =
      ⇑((k.verticalFiberCoord i x).symm.trans (k.verticalFiberCoord j ⟨x.val,hx⟩)) := by
    funext v
    obtain ⟨w,rfl⟩ := (k.verticalFiberCoord i x).surjective v
    simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using
      k.fiberTransition_fderiv_apply hinv x hx w
  rw [eq]
  exact ((k.verticalFiberCoord i x).symm.trans (k.verticalFiberCoord j ⟨x.val,hx⟩)).bijective

/-- Holomorphic changes of coordinates in the adapted atlas have the
two real derivatives needed for the Levi-Civita transformation formula. -/
theorem fiberTransition_contDiffAt [FiniteDimensional ℂ V] (hinv : k.InverseHolomorphic)
    {i j : ι} (x : U.U i) (hx : x.val ∈ U.U j) :
    ContDiffAt ℝ 2 (k.fiberTransition i j (k.chart i x.val).1) (k.chart i x.val).2 := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  let p := k.chart i x.val
  obtain ⟨O, hsub, hO, hp⟩ := mem_nhds_iff.mp (k.inverse_overlap_germ x hx)
  have hol : DifferentiableOn ℂ (k.fiberTransition i j p.1) O := by
    intro z hz
    obtain ⟨hi,hj⟩ := hsub hz
    let y : U.U i := ⟨(k.chart i).symm (p.1,z),
      show (k.chart i).symm _ ∈ (↑(U.U i) : Set X) from
        k.source i ▸ (k.chart i).map_target hi⟩
    have eq : k.chart i y.val = (p.1,z) := (k.chart i).right_inv hi
    have d := (k.fiberTransition_hasFDerivAt hinv y hj).differentiableAt
    rw [eq] at d
    exact d.differentiableWithinAt
  have smooth := (MultiComplexRegularity.differentiableOn_contDiffOn_complex hO hol).contDiffAt
    (hO.mem_nhds hp)
  have le : (2 : WithTop ℕ∞) ≤ ∞ := by
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  exact (smooth.of_le le).restrict_scalars ℝ

/-- Extend the chart coefficient of a vertical field by zero outside
the chart target. All derivatives below are taken at interior points. -/
def fiberField (Y : ∀ x, Vert x) (i : ι) (s : B) (z : V) : V := by
  classical
  exact if h : (s,z) ∈ (k.chart i).target then
    let y : U.U i := ⟨(k.chart i).symm (s,z), show (k.chart i).symm _ ∈ (↑(U.U i) : Set X) from
        k.source i ▸ (k.chart i).map_target h⟩
    k.verticalFiberCoord i y (Y y.val)
  else 0

/-- Metric coefficients on each adapted chart, representing a single
form on the underlying vertical tangent bundle. -/
structure FiberMetricCoordinates (m : ∀ x, Vert x → Vert x → ℝ) where
  metric : ι → B × V → Form V
  represents : ∀ i (x : U.U i) (u v : Vert x.val),
    metric i (k.chart i x.val) (k.verticalFiberCoord i x u) (k.verticalFiberCoord i x v) = m x.val u v
  differentiable : ∀ i (x : U.U i),
    DifferentiableAt ℝ (fun z => metric i ((k.chart i x.val).1,z)) (k.chart i x.val).2
  symmetric : ∀ i (x : U.U i) u v,
    metric i (k.chart i x.val) u v = metric i (k.chart i x.val) v u
  leviCivita : ∀ i (x : U.U i),
    KahlerMetricAt (fun z => metric i ((k.chart i x.val).1,z)) (k.chart i x.val).2

/-- The chartwise Levi-Civita coefficients are constructed from the
closed Hermitian metric, using the Koszul formula in each chart. -/
def FiberMetricCoordinates.ofClosed [FiniteDimensional ℝ V]
    {m : ∀ x, Vert x → Vert x → ℝ} (g : ι → B × V → Form V)
    (represents : ∀ i (x : U.U i) (u v : Vert x.val), g i (k.chart i x.val)
      (k.verticalFiberCoord i x u) (k.verticalFiberCoord i x v) = m x.val u v)
    (smooth : ∀ i (x : U.U i),
      DifferentiableAt ℝ (fun z => g i ((k.chart i x.val).1,z)) (k.chart i x.val).2)
    (symmetric : ∀ i (x : U.U i) u v, g i (k.chart i x.val) u v = g i (k.chart i x.val) v u)
    (hermitian : ∀ i (x : U.U i) u v, g i (k.chart i x.val) (Complex.I • u) (Complex.I • v) =
      g i (k.chart i x.val) u v)
    (positive : ∀ i (x : U.U i) (v : V), v ≠ 0 → 0 < g i (k.chart i x.val) v v)
    (closed : ∀ i (x : U.U i) a u v,
      RelativeSymplectic.exterior (kahlerForm (fun z => g i ((k.chart i x.val).1,z)))
        (k.chart i x.val).2 a u v = 0) :
    k.FiberMetricCoordinates m where
  metric := g
  represents := represents
  differentiable := smooth
  symmetric := symmetric
  leviCivita i x := by
    let p := k.chart i x.val
    have germ : ∀ᶠ z in 𝓝 p.2, ∃ y : U.U i, k.chart i y.val = (p.1,z) := by
      filter_upwards [k.inverse_overlap_germ x x.property] with z hz
      exact ⟨⟨(k.chart i).symm (p.1,z), show (k.chart i).symm _ ∈ (↑(U.U i) : Set X) from
        k.source i ▸ (k.chart i).map_target hz.1⟩, (k.chart i).right_inv hz.1⟩
    refine KahlerMetricAt.ofClosed (smooth i x) ?_ ?_ (positive i x) (closed i x)
    · filter_upwards [germ] with z ⟨y,hy⟩
      simpa only [hy] using symmetric i y
    · filter_upwards [germ] with z ⟨y,hy⟩
      simpa only [hy] using hermitian i y

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem chart_base_eq_of_slice {i j : ι} (x y : U.U i)
    (hx : x.val ∈ U.U j) (hy : y.val ∈ U.U j)
    (eq : (k.chart i y.val).1 = (k.chart i x.val).1) :
    (k.chart j y.val).1 = (k.chart j x.val).1 := by
  rw [k.adapted j ⟨y.val,hy⟩, k.adapted j ⟨x.val,hx⟩]
  congr 1
  apply (k.base i).injOn (k.inBase i y) (k.inBase i x)
  simpa only [← k.adapted i y, ← k.adapted i x] using eq

set_option maxSynthPendingDepth 4 in
/-- The covariant derivative is zero in one adapted chart exactly
when it is zero in another chart through the same point. The comparison
uses the actual vertical tangent fields and the same fiber metric. -/
theorem parallel_iff_on_overlap [FiniteDimensional ℂ V] (hinv : k.InverseHolomorphic)
    {m : ∀ x, Vert x → Vert x → ℝ} (M : k.FiberMetricCoordinates m)
    (Y : ∀ x, Vert x) {i j : ι} (x : U.U i) (hx : x.val ∈ U.U j)
    (hi : DifferentiableAt ℝ (k.fiberField Y i (k.chart i x.val).1) (k.chart i x.val).2)
    (hj : DifferentiableAt ℝ (k.fiberField Y j (k.chart j x.val).1) (k.chart j x.val).2) :
    covariantDerivative (M.leviCivita i x) (k.fiberField Y i (k.chart i x.val).1) = 0 ↔
      covariantDerivative (M.leviCivita j ⟨x.val,hx⟩) (k.fiberField Y j (k.chart j x.val).1) = 0 := by
  let p := k.chart i x.val
  let q := k.chart j x.val
  let F := k.fiberTransition i j p.1
  have hs : x.val ∈ (k.chart i).source := (k.source i).symm ▸ x.property
  have Fp : F p.2 = q.2 := by
    change (k.chart j ((k.chart i).symm p)).2 = _
    rw [(k.chart i).left_inv hs]
  have overlap : ∀ᶠ z in 𝓝 p.2, ∃ (y : U.U i) (hy : y.val ∈ U.U j),
      y.val = (k.chart i).symm (p.1,z) ∧ k.chart i y.val = (p.1,z) ∧
      k.chart j y.val = (q.1,F z) := by
    filter_upwards [k.inverse_overlap_germ x hx] with z hz
    let y : U.U i := ⟨(k.chart i).symm (p.1,z), show (k.chart i).symm _ ∈ (↑(U.U i) : Set X) from
        k.source i ▸ (k.chart i).map_target hz.1⟩
    have iy : k.chart i y.val = (p.1,z) := (k.chart i).right_inv hz.1
    refine ⟨y,hz.2,rfl,iy, Prod.ext ?_ rfl⟩
    have baseEq := congrArg (Prod.fst : B × V → B) iy
    exact k.chart_base_eq_of_slice x y hx hz.2 baseEq
  have deriv_at (z : V) (y : U.U i) (hy : y.val ∈ U.U j) (iy : k.chart i y.val = (p.1,z))
      (v : Vert y.val) :
      fderiv ℝ F z (k.verticalFiberCoord i y v) = k.verticalFiberCoord j ⟨y.val,hy⟩ v := by
    simpa only [iy] using k.fiberTransition_fderiv_apply hinv y hy v
  have scales : ∀ᶠ z in 𝓝 p.2, ∀ u v, M.metric i (p.1,z) u v =
      M.metric j (q.1,F z) (fderiv ℝ F z u) (fderiv ℝ F z v) := by
    filter_upwards [overlap] with z ⟨y,hy,_,iy,jy⟩
    intro u v
    obtain ⟨u,rfl⟩ := (k.verticalFiberCoord i y).surjective u
    obtain ⟨v,rfl⟩ := (k.verticalFiberCoord i y).surjective v
    rw [deriv_at z y hy iy u, deriv_at z y hy iy v, ← iy, ← jy,
      M.represents i y, M.represents j ⟨y.val,hy⟩]
  have coordinate (l : ι) (y : U.U l) :
      k.fiberField Y l (k.chart l y.val).1 (k.chart l y.val).2 =
        k.verticalFiberCoord l y (Y y.val) := by
    have src : y.val ∈ (k.chart l).source := (k.source l).symm ▸ y.property
    have tar : ((k.chart l y.val).1,(k.chart l y.val).2) ∈ (k.chart l).target :=
      (k.chart l).map_source src
    simp only [fiberField, dif_pos tar]
    have eq : (⟨(k.chart l).symm ((k.chart l y.val).1,(k.chart l y.val).2),
        show (k.chart l).symm _ ∈ (↑(U.U l) : Set X) from
        k.source l ▸ (k.chart l).map_target tar⟩ : U.U l) = y :=
      Subtype.ext ((k.chart l).left_inv src)
    exact congrArg (fun y : U.U l => k.verticalFiberCoord l y (Y y.val)) eq
  have field : ∀ᶠ z in 𝓝 p.2, k.fiberField Y j q.1 (F z) =
      fderiv ℝ F z (k.fiberField Y i p.1 z) := by
    filter_upwards [overlap] with z ⟨y,hy,_,iy,jy⟩
    have Xi := coordinate i y
    have Xj := coordinate j ⟨y.val,hy⟩
    rw [iy] at Xi
    change k.fiberField Y j (k.chart j y.val).1 (k.chart j y.val).2 = _ at Xj
    rw [jy] at Xj
    rw [Xi,Xj,deriv_at z y hy iy]
  let G : KahlerMetricAt (fun z => M.metric i (p.1,z)) p.2 := M.leviCivita i x
  exact parallel_iff_of_coordinate_change Fp G (M.leviCivita j ⟨x.val,hx⟩)
    (M.symmetric j ⟨x.val,hx⟩) (M.differentiable i x) (M.differentiable j ⟨x.val,hx⟩)
    (k.fiberTransition_contDiffAt hinv x hx) (k.fiberTransition_bijective hinv x hx) scales
    hi hj field

/-- The condition of being parallel at a point may be tested using a
single adapted chart through that point. -/
theorem parallelAt_iff_in_chart [FiniteDimensional ℂ V] (hinv : k.InverseHolomorphic)
    {m : ∀ x, Vert x → Vert x → ℝ} (M : k.FiberMetricCoordinates m)
    (Y : ∀ x, Vert x) {x : X} {i : ι} (hi : x ∈ U.U i)
    (smooth : ∀ j, x ∈ U.U j →
      DifferentiableAt ℝ (k.fiberField Y j (k.chart j x).1) (k.chart j x).2) :
    (∀ j (hj : x ∈ U.U j),
      covariantDerivative (M.leviCivita j ⟨x,hj⟩) (k.fiberField Y j (k.chart j x).1) = 0) ↔
      covariantDerivative (M.leviCivita i ⟨x,hi⟩) (k.fiberField Y i (k.chart i x).1) = 0 := by
  refine ⟨fun h => h i hi, fun h j hj => ?_⟩
  exact (k.parallel_iff_on_overlap hinv M Y ⟨x,hi⟩ hj (smooth i hi) (smooth j hj)).mp h

local notation "Coeff" => TangentSequence.Coefficient (E := E) (B := B) f

/-- Read the vertical field obtained by applying a vertical-valued base
one-form to a constant chart direction. -/
def coefficientFiberField (D : ∀ x, Coeff x) (i : ι) (b s : B) (z : V) : V := by
  classical
  exact if h : (s,z) ∈ (k.chart i).target then
    let y : U.U i := ⟨(k.chart i).symm (s,z), show (k.chart i).symm _ ∈ (↑(U.U i) : Set X) from
      k.source i ▸ (k.chart i).map_target h⟩
    k.verticalFiberCoord i y (D y.val ((k.baseD i y).symm b))
  else 0

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem baseD_eq_of_same_fiber {i : ι} {x y : U.U i} (h : f y.val = f x.val) :
    k.baseD i y = k.baseD i x := by
  have e := (k.base_derivative i y).mfderiv
  rw [h, (k.base_derivative i x).mfderiv] at e
  ext b
  exact DFunLike.congr_fun e.symm b

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Along the fiber, a constant base chart direction represents a
fixed tangent vector of the base. -/
theorem coefficientFiberField_eventuallyEq (D : ∀ x, Coeff x) {i : ι} (x : U.U i) (b : B) :
    k.coefficientFiberField D i (k.baseD i x b) (k.chart i x.val).1 =ᶠ[𝓝 (k.chart i x.val).2]
      k.fiberField (fun y => D y b) i (k.chart i x.val).1 := by
  let p := k.chart i x.val
  filter_upwards [k.inverse_overlap_germ x x.property] with z hz
  let y : U.U i := ⟨(k.chart i).symm (p.1,z), show (k.chart i).symm _ ∈ (↑(U.U i) : Set X) from
    k.source i ▸ (k.chart i).map_target hz.1⟩
  have iy : k.chart i y.val = (p.1,z) := (k.chart i).right_inv hz.1
  have e : f y.val = f x.val := by
    apply (k.base i).injOn (k.inBase i y) (k.inBase i x)
    rw [← k.adapted i y, ← k.adapted i x, iy]
  have same := k.baseD_eq_of_same_fiber e
  simp only [coefficientFiberField, fiberField, dif_pos hz.1]
  change k.verticalFiberCoord i y (D y.val ((k.baseD i y).symm (k.baseD i x b))) =
    k.verticalFiberCoord i y (D y.val b)
  rw [same, ContinuousLinearEquiv.symm_apply_apply]

/-- The condition that a vertical-valued base one-form takes values in
parallel fields is independent of the adapted chart. Each direction is
transported using the actual derivative of the corresponding base chart. -/
theorem parallelCoefficient_iff_on_overlap [FiniteDimensional ℂ V] (hinv : k.InverseHolomorphic)
    {m : ∀ x, Vert x → Vert x → ℝ} (M : k.FiberMetricCoordinates m)
    (D : ∀ x, Coeff x) {i j : ι} (x : U.U i) (hx : x.val ∈ U.U j) (b : B)
    (hi : DifferentiableAt ℝ
      (k.coefficientFiberField D i (k.baseD i x b) (k.chart i x.val).1) (k.chart i x.val).2)
    (hj : DifferentiableAt ℝ
      (k.coefficientFiberField D j (k.baseD j ⟨x.val,hx⟩ b) (k.chart j x.val).1)
      (k.chart j x.val).2) :
    covariantDerivative (M.leviCivita i x)
      (k.coefficientFiberField D i (k.baseD i x b) (k.chart i x.val).1) = 0 ↔
    covariantDerivative (M.leviCivita j ⟨x.val,hx⟩)
      (k.coefficientFiberField D j (k.baseD j ⟨x.val,hx⟩ b) (k.chart j x.val).1) = 0 := by
  let Y := fun y => D y b
  have gi := k.coefficientFiberField_eventuallyEq D x b
  have gj := k.coefficientFiberField_eventuallyEq D ⟨x.val,hx⟩ b
  have cov_eq (l : ι) (y : U.U l) :
      covariantDerivative (M.leviCivita l y)
        (k.coefficientFiberField D l (k.baseD l y b) (k.chart l y.val).1) =
      covariantDerivative (M.leviCivita l y) (k.fiberField Y l (k.chart l y.val).1) := by
    have germ := k.coefficientFiberField_eventuallyEq D y b
    unfold covariantDerivative
    rw [germ.fderiv_eq, germ.eq_of_nhds]
  rw [cov_eq i x, cov_eq j ⟨x.val,hx⟩]
  exact k.parallel_iff_on_overlap hinv M Y x hx
    (hi.congr_of_eventuallyEq gi.symm) (hj.congr_of_eventuallyEq gj.symm)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
