import NonlinearBKNMorphism.Geometry.Mabuchi.ComponentVolumePullback
import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitSmoothQuotient
import NonlinearBKNMorphism.Geometry.Mabuchi.OrbitPairingRadicalAndDescent
import NonlinearBKNMorphism.Geometry.KahlerFibrations.NormalizedPrimitiveNaturality
import NonlinearBKNMorphism.Geometry.Mabuchi.KahlerMetricRealization
import NonlinearBKNMorphism.Analysis.HarmonicMaps.CompactRealFormMetricDescent

noncomputable section
open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.SmoothHomotopyPrimitive
open NzLean.NonlinearHarmonicMetrics.KahlerMetricRealization
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Analysis.HarmonicMaps.CompactRealFormMetricDescent
namespace ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
open Orbit.HolAction Orbit.LieChart

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E]
    {P : Orbit.LieChart G E}
    {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {A : Orbit.HolAction P n Y} {Ω : Forms n Y}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A coset specifies the actual form on the compact manifold. -/
def orbitForm (A : Orbit.HolAction P n Y) (Ω : Forms n Y) (q : G ⧸ A.stabilizer Ω) :=
  A.orbit Ω (rep q)

lemma orbitForm_project (A : Orbit.HolAction P n Y) (Ω : Forms n Y) (a : G) :
    orbitForm A Ω (project (A.stabilizer Ω) a) = A.orbit Ω a :=
  A.orbit_project (project_rep _)

lemma orbitForm_smul (A : Orbit.HolAction P n Y) (Ω : Forms n Y) (a : G)
    (q : G ⧸ A.stabilizer Ω) :
    orbitForm A Ω (a • q) = pull (A.back a) (orbitForm A Ω q) := by
  have hp : project (A.stabilizer Ω) (a * rep q) = a • q :=
    congrArg (fun x => a • x) (project_rep q)
  rw [← hp, orbitForm_project, A.orbit_mul]
  rfl

private lemma orbitForm_kahler (A : Orbit.HolAction P n Y) (hΩ : Kahler Ω)
    (q : G ⧸ A.stabilizer Ω) : Kahler (orbitForm A Ω q) := by
  let f := A.back (rep q)
  refine ⟨fun c => hΩ.1 (move f c), ?_⟩
  intro c d z g hz hg hd he a b
  exact hΩ.2 (move f c) (move f d) z g hz hg hd
    (he.mono fun _ hxy => congrArg (fun y => f.e y) hxy) a b

/-- A normalized potential for the derivative of a plot of the orbit. -/
def OnPlot (A : Orbit.HolAction P n Y) (Ω : Forms n Y)
    (φ : W → G ⧸ A.stabilizer Ω) (z v : W) (u : smoothFunctions n Y) : Prop :=
  (∀ (c : Patch n Y) y, y ∈ c.dom → ∀ a b,
    ddc u.val c y a b =
      fderiv ℝ (fun t => orbitForm A Ω (φ t) c y a b) z v) ∧
  ∀ x, (∫ y in connectedComponent x, u.val y ∂kahlerVolume (orbitForm A Ω (φ z))) = 0

/-- The intrinsic potential is normalized at the actual orbit form at q. -/
def Represents (A : Orbit.HolAction P n Y) (Ω : Forms n Y)
    [ChartedSpace W (G ⧸ A.stabilizer Ω)] (q : G ⧸ A.stabilizer Ω)
    (v : W) (u : smoothFunctions n Y) : Prop :=
  (∀ (c : Patch n Y) y, y ∈ c.dom → ∀ a b,
    ddc u.val c y a b = fderiv ℝ (fun t => orbitForm A Ω ((chartAt W q).symm t) c y a b)
      (chartAt W q q) v) ∧
  ∀ x, (∫ y in connectedComponent x, u.val y ∂kahlerVolume (orbitForm A Ω q)) = 0

/-- The volume-normalized L² pairing of the two real potentials. -/
def orbitPair (Ω : Forms n Y) (u v : smoothFunctions n Y) : ℝ :=
  ((kahlerVolume Ω).real univ)⁻¹ * ∫ y, u.val y * v.val y ∂kahlerVolume Ω

private def pairingTensor [FiniteDimensional ℝ W] (hΩ : Kahler Ω)
    (T : W →ₗ[ℝ] smoothFunctions n Y) : Bil W := by
  let _ := ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives.volume_finite hΩ
  let L := (smoothFunctions n Y).subtype.comp T
  let B := Orbit.integralPairing (kahlerVolume Ω) L (fun v => (T v).property.1)
  let C : W →ₗ[ℝ] (W →L[ℝ] ℝ) :=
    { toFun := fun u => LinearMap.toContinuousLinearMap (B u)
      map_add' := by
        intro u v
        exact ContinuousLinearMap.ext fun w => DFunLike.congr_fun (map_add B u v) w
      map_smul' := by
        intro r u
        exact ContinuousLinearMap.ext fun w => DFunLike.congr_fun (map_smul B r u) w }
  exact LinearMap.toContinuousLinearMap C

private lemma pairing_apply [FiniteDimensional ℝ W] (hΩ : Kahler Ω)
    (T : W →ₗ[ℝ] smoothFunctions n Y) (u v : W) :
    pairingTensor hΩ T u v = orbitPair Ω (T u) (T v) := rfl

private lemma pair_pos (hΩ : Kahler Ω) {u : smoothFunctions n Y} (hu : u ≠ 0) :
    0 < orbitPair Ω u u := by
  let _ := ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives.volume_finite hΩ
  have hne : ∃ x, u.val x ≠ 0 := by
    by_contra! h
    exact hu (Subtype.ext (funext h))
  obtain ⟨x,hx⟩ := hne
  have hm : 0 < (kahlerVolume Ω).real univ :=
    ENNReal.toReal_pos (ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives.volume_pos hΩ MeasurableSet.univ
      (x := x) univ_mem).ne' (measure_ne_top _ _)
  refine mul_pos (inv_pos.mpr hm) ?_
  have hc := u.property.1.mul u.property.1
  have hi := Orbit.integrable_continuous (μ := kahlerVolume Ω) hc
  apply (integral_pos_iff_support_of_nonneg (fun y => mul_self_nonneg (u.val y)) hi).mpr
  exact ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives.volume_pos hΩ hc.isOpen_support.measurableSet
    (hc.isOpen_support.mem_nhds (show x ∈ Function.support (u.val * u.val)
      from mul_ne_zero hx hx))

private def pullSmooth (f : Bihol n Y) : smoothFunctions n Y →ₗ[ℝ] smoothFunctions n Y where
  toFun u := ⟨u.val ∘ f.e, u.property.1.comp f.e.continuous,
    fun c => u.property.2 (move f c)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def change (P : Orbit.LieChart G E) (s : W → G) (p : W × W) :=
  P.e ((s p.1)⁻¹ * s p.2)

private def speed (P : Orbit.LieChart G E) (s : W → G) (z : W) : W →L[ℝ] E :=
  (fderiv ℝ (change P s) (z,z)).comp (ContinuousLinearMap.inr ℝ W W)

private def Regular (P : Orbit.LieChart G E) (s : W → G) (z : W) : Prop :=
  DifferentiableAt ℝ (change P s) (z,z) ∧ ∀ᶠ y in 𝓝 z, (s z)⁻¹ * s y ∈ P.e.source

variable [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
private lemma speed_regular (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    {s : W → G} {z : W} (hs : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,E) ∞ s z) :
    ContDiffAt ℝ ∞ (speed P s) z ∧ ∀ᶠ x in 𝓝 z, Regular P s x := by
  let D (p : W × W) := (s p.1)⁻¹ * s p.2
  have hD : ContMDiffAt 𝓘(ℝ,W × W) 𝓘(ℝ,E) ∞ D (z,z) :=
    (hs.comp (z,z) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)).inv.mul
      (hs.comp (z,z) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
  have hd : D (z,z) = 1 := inv_mul_cancel _
  have h : ContDiffAt ℝ ∞ (change P s) (z,z) :=
    contMDiffAt_iff_contDiffAt.mp ((hd.symm ▸ he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e
      (D (z,z))).comp (z,z) hD)
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ (change P s)) (z,z) := h.fderiv_right (by simp)
  constructor
  · exact (hf.comp z (f := fun x => (x,x)) (contDiffAt_id.prodMk contDiffAt_id)).clm_comp contDiffAt_const
  have hm : ∀ᶠ p in 𝓝 (z,z), D p ∈ P.e.source :=
    hD.continuousAt (P.e.open_source.mem_nhds (hd.symm ▸ P.one_mem))
  rw [nhds_prod_eq] at hm
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hm
  have hd' := (h.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have hdiag : ContinuousAt (fun x => (x,x)) z := continuousAt_id.prodMk continuousAt_id
  filter_upwards [hU, eventually_eventually_nhds.mpr hV, hdiag.eventually hd'] with x hx hv hx'
  refine ⟨hx'.differentiableAt (by simp), ?_⟩
  filter_upwards [hv] with y hy
  exact hUV (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩)

omit [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G] in
private lemma lift_derivative (hΩ : Kahler Ω)
    {φ : W → G ⧸ A.stabilizer Ω} {s : W → G} {z : W}
    (hp : ∀ᶠ t in 𝓝 z, project (A.stabilizer Ω) (s t) = φ t)
    (hr : Regular P s z) (c : Patch n Y) (y a b : Coord n) :
    HasFDerivAt (fun t => orbitForm A Ω (φ t) c y a b)
      ((fderiv ℝ (fun u => A.orbit Ω (P.e.symm u) (move (A.back (s z)) c) y a b) 0).comp
        (speed P s z)) z := by
  let K := fun t => change P s (z,t)
  let D := move (A.back (s z)) c
  let H := fun u => A.orbit Ω (P.e.symm u) D y a b
  have hj : HasFDerivAt (fun t => (z,t)) (ContinuousLinearMap.inr ℝ W W) z :=
    (hasFDerivAt_const z z).prodMk (ContinuousLinearMap.id ℝ W).hasFDerivAt
  have hk : HasFDerivAt K (speed P s z) z := hr.1.hasFDerivAt.comp z hj
  have hh : HasFDerivAt H (fderiv ℝ H 0) (K z) := by
    rw [show K z = 0 by simp [K,change,P.centre]]
    exact ((A.coefficient_at hΩ D y a b).differentiableAt (by simp)).hasFDerivAt
  apply (hh.comp z hk).congr_of_eventuallyEq
  filter_upwards [hp,hr.2] with t ht h
  change orbitForm A Ω (φ t) c y a b = A.orbit Ω (P.e.symm (P.e ((s z)⁻¹ * s t))) D y a b
  rw [← ht, orbitForm_project, P.e.left_inv h]
  exact congrArg (fun α : Forms n Y => α c y a b)
    (show A.orbit Ω (s t) = pull (A.back (s z)) (A.orbit Ω ((s z)⁻¹ * s t)) by
      rw [← A.orbit_mul, mul_inv_cancel_left])

variable [ChartedSpace W (G ⧸ A.stabilizer Ω)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ A.stabilizer Ω)]

omit [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ A.stabilizer Ω)] in
private lemma local_lift (Q : Orbit.SmoothOrbitQuotient A Ω W)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    {φ : W → G ⧸ A.stabilizer Ω} {z : W}
    (hφ : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ φ z) :
    ∃ s : W → G, ContDiffAt ℝ ∞ (speed P s) z ∧
      ∀ᶠ x in 𝓝 z, Regular P s x ∧ ∀ᶠ t in 𝓝 x, project (A.stabilizer Ω) (s t) = φ t := by
  obtain ⟨r,hr,hp⟩ := Q.lift (φ z)
  obtain ⟨hc,hs⟩ := speed_regular he (hr.comp z hφ)
  exact ⟨r ∘ φ,hc,hs.and (eventually_eventually_nhds.mpr (hφ.continuousAt.eventually hp))⟩

private lemma chart_obs_diff (Q : Orbit.SmoothOrbitQuotient A Ω W) (hΩ : Kahler Ω)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    (q : G ⧸ A.stabilizer Ω) (c : Patch n Y) (y a b : Coord n) :
    DifferentiableAt ℝ (fun t => orbitForm A Ω ((chartAt W q).symm t) c y a b)
      (chartAt W q q) := by
  have hq := (chartAt W q).map_source (mem_chart_source W q)
  obtain ⟨s,_,h⟩ := local_lift Q he
    (contMDiffOn_chart_symm.contMDiffAt ((chartAt W q).open_target.mem_nhds hq))
  exact (lift_derivative hΩ h.self_of_nhds.2 h.self_of_nhds.1 c y a b).differentiableAt

private lemma plot_chart (Q : Orbit.SmoothOrbitQuotient A Ω W) (hΩ : Kahler Ω)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    (J : (G ⧸ A.stabilizer Ω) → W →ₗ[ℝ] smoothFunctions n Y)
    (hJ : ∀ q v, Represents A Ω q v (J q v))
    {φ : W → G ⧸ A.stabilizer Ω} {z : W}
    (hφ : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ φ z) (v : W) :
    OnPlot A Ω φ z v (J (φ z) (fderiv ℝ (fun t => chartAt W (φ z) (φ t)) z v)) := by
  let q := φ z
  let e := chartAt W q
  let K : W → W := fun t => e (φ t)
  have hq : q ∈ e.source := mem_chart_source W q
  have hk : DifferentiableAt ℝ K z :=
    (contMDiffAt_iff_contDiffAt.mp ((contMDiffOn_chart.contMDiffAt
      (e.open_source.mem_nhds hq)).comp z hφ)).differentiableAt (by simp)
  have hj := hJ q (fderiv ℝ K z v)
  refine ⟨?_,hj.2⟩
  intro c y hy a b
  refine (hj.1 c y hy a b).trans ?_
  have hobs := chart_obs_diff Q hΩ he q c y a b
  have hc := hobs.hasFDerivAt.comp z (f := K) hk.hasFDerivAt
  have heq : (fun t => orbitForm A Ω (φ t) c y a b) =ᶠ[𝓝 z]
      ((fun t => orbitForm A Ω (e.symm t) c y a b) ∘ K) := by
    filter_upwards [hφ.continuousAt.eventually (e.open_source.mem_nhds hq)] with t ht
    change orbitForm A Ω (φ t) c y a b = orbitForm A Ω (e.symm (e (φ t))) c y a b
    rw [e.left_inv ht]
  exact (DFunLike.congr_fun (hc.congr_of_eventuallyEq heq).fderiv v).symm

omit [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [ChartedSpace W (G ⧸ A.stabilizer Ω)] [IsManifold 𝓘(ℝ,W) ∞ (G ⧸ A.stabilizer Ω)] in
private lemma lift_plot (hΩ : Kahler Ω)
    (L : E →ₗ[ℝ] smoothFunctions n Y)
    (hD : ∀ X (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ddc (L X).val c z a b = A.dF Ω X c z a b)
    (hN : ∀ X x, (∫ y in connectedComponent x, (L X).val y ∂kahlerVolume Ω) = 0)
    {φ : W → G ⧸ A.stabilizer Ω} {s : W → G} {z : W}
    (hp : ∀ᶠ t in 𝓝 z, project (A.stabilizer Ω) (s t) = φ t)
    (hr : Regular P s z) (v : W) :
    OnPlot A Ω φ z v (pullSmooth (A.back (s z)) (L (speed P s z v))) := by
  constructor
  · intro c y hy a b
    rw [(lift_derivative hΩ hp hr c y a b).fderiv]
    exact hD _ (move (A.back (s z)) c) y hy a b
  · intro x
    rw [← hp.self_of_nhds, orbitForm_project]
    exact (integral_component_pull (A.back (s z)) Ω _ (L (speed P s z v)).property.1 x).trans
      (hN _ _)

private lemma exists_plot (Q : Orbit.SmoothOrbitQuotient A Ω W) (hΩ : Kahler Ω)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    (L : E →ₗ[ℝ] smoothFunctions n Y)
    (hD : ∀ X (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ddc (L X).val c z a b = A.dF Ω X c z a b)
    (hN : ∀ X x, (∫ y in connectedComponent x, (L X).val y ∂kahlerVolume Ω) = 0)
    (q : G ⧸ A.stabilizer Ω) :
    ∃ D : W →ₗ[ℝ] smoothFunctions n Y, ∀ v, Represents A Ω q v (D v) := by
  let z := chartAt W q q
  have hq := (chartAt W q).map_source (mem_chart_source W q)
  obtain ⟨s,_,h⟩ := local_lift Q he
    (contMDiffOn_chart_symm.contMDiffAt ((chartAt W q).open_target.mem_nhds hq))
  refine ⟨(pullSmooth (A.back (s z))).comp (L.comp (speed P s z).toLinearMap),fun v => ?_⟩
  have h' := lift_plot hΩ L hD hN h.self_of_nhds.2 h.self_of_nhds.1 v
  unfold OnPlot at h'
  rw [(chartAt W q).left_inv (mem_chart_source W q)] at h'
  exact h'

omit [ChartedSpace E G] [LieGroup 𝓘(ℝ,E) ∞ G]
    [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma pair_pull (f : Bihol n Y) (Ω : Forms n Y) (u v : smoothFunctions n Y) :
    orbitPair (pull f Ω) (pullSmooth f u) (pullSmooth f v) = orbitPair Ω u v := by
  have hm : Measure.map f.e (kahlerVolume (pull f Ω)) univ = kahlerVolume Ω univ := by
    rw [map_kahlerVolume]
  rw [Measure.map_apply f.e.continuous.measurable MeasurableSet.univ, Set.preimage_univ] at hm
  have hh := integral_map (μ := kahlerVolume (pull f Ω)) f.e.continuous.measurable.aemeasurable
    (u.property.1.mul v.property.1).aestronglyMeasurable
  rw [map_kahlerVolume] at hh
  exact congrArg₂ (fun x y : ℝ => x⁻¹ * y) (congrArg ENNReal.toReal hm) hh.symm

private lemma translated_plot (Q : Orbit.SmoothOrbitQuotient A Ω W) (hΩ : Kahler Ω)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    (J : (G ⧸ A.stabilizer Ω) → W →ₗ[ℝ] smoothFunctions n Y)
    (hJ : ∀ q v, Represents A Ω q v (J q v)) (g : G) (q : G ⧸ A.stabilizer Ω) (v : W) :
    J (g • q) (chartDifferential W W (fun x => g • x) q v) = pullSmooth (A.back g) (J q v) := by
  let e := chartAt W q
  let z := e q
  let φ : W → G ⧸ A.stabilizer Ω := fun t => g • e.symm t
  have hq : e.symm z = q := e.left_inv (mem_chart_source W q)
  have hx : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ e.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds
      (e.map_source (mem_chart_source W q)))
  have hφ : ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ φ z :=
    Q.act.contMDiffAt.comp z ((contMDiffAt_const (c := g)).prodMk hx)
  have hj := plot_chart Q hΩ he J hJ hφ v
  have heq : φ z = g • q := congrArg (fun y => g • y) hq
  unfold OnPlot at hj
  rw [heq] at hj
  refine smoothFunctions_unique (orbitForm_kahler A hΩ (g • q)) _ _ hj.2 ?_ ?_
  · intro x
    rw [orbitForm_smul]
    exact (integral_component_pull (A.back g) _ _ (J q v).property.1 x).trans ((hJ q v).2 _)
  · intro c y hy a b
    refine (hj.1 c y hy a b).trans ?_
    simp only [φ, orbitForm_smul]
    exact ((hJ q v).1 (move (A.back g) c) y hy a b).symm

private lemma smoothReparam {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : Bil D)
    {L : V → V →L[ℝ] D} {z : V} (hL : ContDiffAt ℝ ∞ L z) :
    ContDiffAt ℝ ∞ (fun x => reparam B (L x)) z := by
  have hc : ContDiffAt ℝ ∞ (fun x => (ContinuousLinearMap.compL ℝ V D ℝ).flip (L x)) z :=
    (ContinuousLinearMap.compL ℝ V D ℝ).flip.contDiff.contDiffAt.comp z hL
  exact hc.clm_comp ((contDiffAt_const (c := B)).clm_comp hL)

private lemma smooth_metric [FiniteDimensional ℝ E] (Q : Orbit.SmoothOrbitQuotient A Ω W)
    (hΩ : Kahler Ω) (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    (L : E →ₗ[ℝ] smoothFunctions n Y)
    (hD : ∀ X (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ddc (L X).val c z a b = A.dF Ω X c z a b)
    (hN : ∀ X x, (∫ y in connectedComponent x, (L X).val y ∂kahlerVolume Ω) = 0)
    (J : (G ⧸ A.stabilizer Ω) → W →ₗ[ℝ] smoothFunctions n Y)
    (hJ : ∀ q v, Represents A Ω q v (J q v))
    (g : (G ⧸ A.stabilizer Ω) → Bil W)
    (hg : ∀ q v w, g q v w = orbitPair (orbitForm A Ω q) (J q v) (J q w))
    (q : G ⧸ A.stabilizer Ω) (z : W) (hz : z ∈ (chartAt W q).target) :
    ContDiffAt ℝ ∞ (twoChart g q) z := by
  let e := chartAt W q
  have hp : ∀ x ∈ e.target, ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,W) ∞ e.symm x :=
    fun _ hx => contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hx)
  obtain ⟨s,hs,hr⟩ := local_lift Q he (hp z hz)
  let B := pairingTensor hΩ L
  have hb := smoothReparam B hs
  apply hb.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hz, hr] with x hx h
  have H (v : W) : J (e.symm x) (chartD q x v) =
      pullSmooth (A.back (s x)) (L (speed P s x v)) := by
    have h₁ := plot_chart Q hΩ he J hJ (hp x hx) v
    have h₂ := lift_plot hΩ L hD hN h.2 h.1 v
    exact smoothFunctions_unique (orbitForm_kahler A hΩ (e.symm x)) _ _ h₁.2 h₂.2
      (fun c y hy a b => (h₁.1 c y hy a b).trans (h₂.1 c y hy a b).symm)
  ext v w
  change g (e.symm x) (chartD q x v) (chartD q x w) = B (speed P s x v) (speed P s x w)
  rw [hg, H, H, ← h.2.self_of_nhds, orbitForm_project]
  exact pair_pull (A.back (s x)) Ω _ _

/-- The derivative into Mabuchi space is represented by normalized
smooth potentials on every component. Its volume-normalized L² pairing
is a smooth positive definite tensor invariant under left translation. -/
theorem exists_orbitMetric [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (Q : Orbit.SmoothOrbitQuotient A Ω W) (hΩ : Kahler Ω)
    (he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ P.e (1 : G))
    (L : E →ₗ[ℝ] smoothFunctions n Y)
    (hD : ∀ X (c : Patch n Y) z, z ∈ c.dom → ∀ a b,
      ddc (L X).val c z a b = A.dF Ω X c z a b)
    (hN : ∀ X x, (∫ y in connectedComponent x, (L X).val y ∂kahlerVolume Ω) = 0) :
    ∃ (J : (G ⧸ A.stabilizer Ω) → W →ₗ[ℝ] smoothFunctions n Y)
      (g : (G ⧸ A.stabilizer Ω) → Bil W),
      (∀ q v, Represents A Ω q v (J q v)) ∧
      (∀ q v w, g q v w = orbitPair (orbitForm A Ω q) (J q v) (J q w)) ∧
      g ∈ RiemannianMetrics W (G ⧸ A.stabilizer Ω) ∧
      ∀ (a : G) q v w, g (a • q) (chartDifferential W W (fun x => a • x) q v)
        (chartDifferential W W (fun x => a • x) q w) = g q v w := by
  choose J hJ using exists_plot Q hΩ he L hD hN
  let g := fun q => pairingTensor (orbitForm_kahler A hΩ q) (J q)
  have hg (q) (v w : W) : g q v w = orbitPair (orbitForm A Ω q) (J q v) (J q w) :=
    pairing_apply _ _ _ _
  refine ⟨J,g,hJ,hg,⟨?_,?_,smooth_metric Q hΩ he L hD hN J hJ g hg⟩,?_⟩
  · intro q v w
    rw [hg,hg]
    unfold orbitPair
    congr 1
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  · intro q v hv
    rw [hg]
    apply pair_pos (orbitForm_kahler A hΩ q)
    intro hz
    apply hv
    apply Q.immersion q v
    intro c y hy a b
    have h := (hJ q v).1 c y hy a b
    rw [hz] at h
    exact h.symm.trans (by
      change ddc (fun _ : Y => (0 : ℝ)) c y a b = 0
      simp [ddc, Function.comp_def])
  · intro a q v w
    rw [hg, hg, translated_plot Q hΩ he J hJ, translated_plot Q hΩ he J hJ, orbitForm_smul]
    exact pair_pull _ _ _ _

end ComplexFiberBundle.Geometry.Mabuchi.Homogeneous
end
