import NonlinearBKNMorphism.Geometry.Correspondence.MixedGraph
import NonlinearBKNMorphism.Geometry.Coupling.SymplecticSlice
import NonlinearBKNMorphism.Analysis.Bochner.MetricCharts
import NonlinearBKNMorphism.Analysis.Integration.BalancedDensity
import NonlinearBKNMorphism.Geometry.Coupling.FiberTransport

/-!
# The vertical coordinate measure for the compact fiber integral

The factorial in the change of variables comes from the exterior power
on the fiber. The chart is an arbitrary smooth real parametrization.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Bochner MetricTensor MeasureTheory Set Filter
open scoped Topology ContDiff Manifold

variable {A B V X S Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [FiniteDimensional ℝ V]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}

local notation "m" => Module.finrank ℝ V / 2
local notation "eV" => Module.finBasis ℝ V

namespace SymplecticSlice

variable (F : SymplecticSlice V Y f s W) (c : OpenPartialHomeomorph Y V)
    (hf : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c c.source)
    (hb : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ c.symm c.target)

def skew (y : Y) :=
  verticalMatrix (fun i => chartInverse c y (eV i)) (val F.omega y)

include hf hb

omit [TopologicalSpace S] in
theorem skew_density (y : Y) (hy : y ∈ c.source) :
    0 < (F.skew c y).det ∧
    F.metric.chartDensity eV m c y =
      (((Module.finrank ℝ V / 2)).factorial : ℝ) * Real.sqrt (F.skew c y).det := by
  let g := F.metric
  let L := (D V V c y).toLinearMap
  let R := (chartInverse c y).toLinearMap
  let J := F.J y
  let K := (L.comp J).comp R
  have hr (v : V) : R (L v) = v := chartInverse_forward c hf hb y hy v
  have hl (v : V) : L (R v) = v := forward_chartInverse c hf hb y hy v
  have hk : K.comp K = (-1 : ℝ) • LinearMap.id := by
    ext v
    change L (J (R (L (J (R v))))) = (-1 : ℝ) • v
    rw [hr, show ∀ z, J (J z) = -z from F.square y, neg_one_smul, map_neg, hl]
  have hdet : |LinearMap.det K| = 1 := by
    have h := congrArg (fun M : V →ₗ[ℝ] V => |LinearMap.det M|) hk
    simp only [LinearMap.det_comp, abs_mul, LinearMap.det_smul, abs_pow, abs_neg,
      abs_one, one_pow, LinearMap.det_id, mul_one] at h
    nlinarith [abs_nonneg (LinearMap.det K)]
  have he : F.skew c y = LinearMap.BilinForm.toMatrix eV
      ((g.chartGram c y).comp K LinearMap.id) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change val F.omega y ![R (eV i),R (eV j)] =
      g.form y (R (L (J (R (eV i))))) (R (eV j))
    rw [hr]
    exact (F.compatible y _ _).symm
  have eq : g.chartDensity eV m c y = (((Module.finrank ℝ V / 2)).factorial : ℝ) * Real.sqrt |(F.skew c y).det| := by
    rw [he,LinearMap.BilinForm.toMatrix_comp eV eV, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, LinearMap.det_toMatrix, LinearMap.det_toMatrix,
      LinearMap.det_id, mul_one, abs_mul, hdet, one_mul]
    rfl
  have hp := g.chartDensity_pos eV m c hf hb y hy
  have hn : (F.skew c y).det ≠ 0 := by
    intro hz
    simp [eq, hz] at hp
  have hs : (F.skew c y).transpose = -(F.skew c y) := by
    ext i j
    exact swap_two (val F.omega y) _ _
  have h := PositiveBivector.skew_det_pos _ hs hn
  rw [abs_of_pos h] at eq
  exact ⟨h,eq⟩

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

omit [TopologicalSpace S] in
theorem transfer (a : Y → ℝ) (t : V → ℝ) (hc : Continuous t)
    (hk : HasCompactSupport t) (ht : tsupport t ⊆ c.target)
    (ha : ∀ y ∉ c.source, a y = 0)
    (he : ∀ y ∈ c.source, t (c y) = a y * Real.sqrt (F.skew c y).det) :
    Integrable a F.measure ∧ (∫ y, a y ∂F.measure) =
      (((Module.finrank ℝ V / 2)).factorial : ℝ) * ∫ z, t z ∂(Module.finBasis ℝ V).addHaar := by
  let g := F.metric
  let J := g.chartInverseDensity eV m c hf hb
  have h := J.changeOfVariables (fun z => (((Module.finrank ℝ V / 2)).factorial : ℝ) * t z)
    (continuous_const.mul hc) hk.mul_left (tsupport_mul_subset_right.trans ht)
  have eq : (fun y => c.source.indicator J.J y * ((((Module.finrank ℝ V / 2)).factorial : ℝ) * t (c y))) = a := by
    funext y
    by_cases hy : y ∈ c.source
    · rw [indicator_of_mem hy,he y hy,mul_comm (a y),← mul_assoc _ _ (a y)]
      have he' : J.J y = ((((Module.finrank ℝ V / 2)).factorial : ℝ) * Real.sqrt (F.skew c y).det)⁻¹ :=
        congrArg Inv.inv (F.skew_density c hf hb y hy).2
      rw [he', inv_mul_cancel_left₀ (mul_pos (by positivity : 0 < (((Module.finrank ℝ V / 2)).factorial : ℝ))
        (Real.sqrt_pos_of_pos (F.skew_density c hf hb y hy).1)).ne']
    · rw [indicator_of_notMem hy,zero_mul,ha y hy]
  rw [eq,integral_const_mul] at h
  exact h

end SymplecticSlice

open FiberTransport

variable {F : ∀ s, SymplecticSlice V Y f s W} {q : OpenPartialHomeomorph S B}

/-- A relative coordinate box. The change of fiber chart is allowed
to vary with the base. The compact subset only controls the cutoff. -/
structure RelativePatch (F : ∀ s, SymplecticSlice V Y f s W) (q : OpenPartialHomeomorph S B) where
  O : Set V
  fiber : IsOpen O
  c : B → OpenPartialHomeomorph Y V
  target : ∀ b ∈ q.target, (c b).target = O
  forward : ∀ b ∈ q.target, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (c b) (c b).source
  backward : ∀ b ∈ q.target, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (c b).symm (c b).target
  p : B × V → X
  smooth : ContMDiffOn 𝓘(ℝ,B × V) 𝓘(ℝ,A) ∞ p (q.target ×ˢ O)
  onto : ∀ t ∈ q.target ×ˢ O, Function.Surjective (D (B × V) A p t)
  param : ∀ b ∈ q.target, ∀ z ∈ O, p (b,z) = (F (q.symm b)).incl ((c b).symm z)
  weight : X → ℝ
  regular : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ) ∞ weight
  K : Set V
  compact : IsCompact K
  inside : K ⊆ O
  support : ∀ b ∈ q.target, ∀ y, (F (q.symm b)).incl y ∈ tsupport weight →
    y ∈ (c b).source ∧ c b y ∈ K

namespace RelativePatch
variable (P : RelativePatch F q) {b : B}

def cutoff := (q.target ×ˢ P.O).indicator (P.weight ∘ P.p)

def form := plot W P.p

omit [ChartedSpace B S] [FiniteDimensional ℝ V] in
theorem cutoff_reg (t : B × V) (ht : t ∈ q.target ×ˢ P.O) : ContDiffAt ℝ 1 P.cutoff t := by
  have ho := q.open_target.prod P.fiber
  have h : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ) ∞ (P.weight ∘ P.p) t :=
    (P.regular _).comp t (P.smooth.contMDiffAt (ho.mem_nhds ht))
  exact ((contMDiffAt_iff_contDiffAt.mp h).of_le (by simp)).congr_of_eventuallyEq
    ((ho.eventually_mem ht).mono fun _ hy => indicator_of_mem hy _)

omit [ChartedSpace B S] [FiniteDimensional ℝ V] in
theorem cutoff_zero (b : B) (hb : b ∈ q.target) (z : V) (hz : z ∉ P.K) :
    P.cutoff (b,z) = 0 := by
  by_cases h : z ∈ P.O
  · have ht : z ∈ (P.c b).target := by rwa [P.target b hb]
    rw [cutoff,indicator_of_mem (show (b,z) ∈ q.target ×ˢ P.O from ⟨hb,h⟩),Function.comp_apply,
      P.param b hb z h]
    by_contra hn
    have he := (P.support b hb _ (subset_tsupport _ hn)).2
    exact hz (by rwa [(P.c b).right_inv ht] at he)
  · exact indicator_of_notMem (show (b,z) ∉ q.target ×ˢ P.O from fun ht => h ht.2) _

omit [ChartedSpace B S] [FiniteDimensional ℝ V] in
theorem vertical (hb : b ∈ q.target) (y : Y) (hy : y ∈ (P.c b).source) (v : V) :
    D (B × V) A P.p (b,P.c b y) (0,v) =
      D V A (F (q.symm b)).incl y (chartInverse (P.c b) y v) := by
  let c := P.c b
  let z := c y
  let G := F (q.symm b)
  have hz : z ∈ P.O := (P.target b hb) ▸ c.map_source hy
  have hm : (P.p ∘ fun v : V => (b,v)) =ᶠ[𝓝 z] G.incl ∘ c.symm :=
    (P.fiber.eventually_mem hz).mono fun w hw => P.param b hb w hw
  have hp := (P.smooth.contMDiffAt ((q.open_target.prod P.fiber).mem_nhds
    (show (b,z) ∈ q.target ×ˢ P.O from ⟨hb,hz⟩))).mdifferentiableAt (by simp)
  have hd : HasFDerivAt (Prod.mk b) (ContinuousLinearMap.inr ℝ B V) z := (hasFDerivAt_const b z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have hg : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,A) G.incl (c.symm z) :=
    (G.smooth _).mdifferentiableAt (by simp)
  have hc := ((P.backward b hb).contMDiffAt (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt
    (by simp)
  have eq := hm.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,A))
  rw [mfderiv_comp _ hp hd.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hd.fderiv,
    mfderiv_comp _ hg hc] at eq
  have d : D (B × V) A P.p (b,z) (0,v) = D V A G.incl (c.symm z) (chartInverse c y v) :=
    DFunLike.congr_fun eq v
  rwa [show c.symm z = y from c.left_inv hy] at d

omit [ChartedSpace B S] in
theorem matrix (hb : b ∈ q.target) (y : Y) (hy : y ∈ (P.c b).source) :
    verticalMatrix (fun j => (0,eV j)) (P.form (b,P.c b y)) =
      (F (q.symm b)).skew (P.c b) y := by
  ext i j
  rw [show P.form = plot W P.p from rfl]
  change plot W P.p (b,P.c b y) ![(0,eV i),(0,eV j)] =
    val (F (q.symm b)).omega y ![chartInverse (P.c b) y (eV i),chartInverse (P.c b) y (eV j)]
  rw [plot_eval, P.vertical hb y hy,P.vertical hb y hy,
    P.param b hb _ ((P.target b hb) ▸ (P.c b).map_source hy),(P.c b).left_inv hy]
  exact (val_pull _ _ _ _ _).symm

variable [FiniteDimensional ℝ B]

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
private theorem projected_zero (t : B × V) (ht : t ∈ q.target ×ˢ P.O) (v : V) :
    D (B × V) B (f ∘ P.p) t (0,v) = 0 := by
  obtain ⟨b,z⟩ := t
  by_cases h : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) (f ∘ P.p) (b,z)
  · have he : ((f ∘ P.p) ∘ Prod.mk b) =ᶠ[𝓝 z] fun _ => q.symm b := by
      filter_upwards [P.fiber.mem_nhds ht.2] with w hw
      simp only [Function.comp_apply,P.param b ht.1 w hw,SymplecticSlice.projects]
    have hd : HasFDerivAt (Prod.mk b) (ContinuousLinearMap.inr ℝ B V) z :=
      (hasFDerivAt_const b z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
    have e := he.mfderiv_eq (I := 𝓘(ℝ,V)) (I' := 𝓘(ℝ,B))
    rw [mfderiv_comp z h hd.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv,hd.fderiv,mfderiv_const] at e
    exact DFunLike.congr_fun e v
  · unfold D
    rw [mfderiv_zero_of_not_mdifferentiableAt h]
    rfl

theorem closed (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W) :
    ClosedChart eV q.target P.O P.form := by
  have ho := q.open_target.prod P.fiber
  have h := (regularity_plot hs ho P.smooth).1
  refine ⟨q.open_target,P.fiber,fun _ ht =>
    (h.contDiffAt (ho.mem_nhds ht)).of_le (by simp), ?_,?_⟩
  · intro t ht u v w
    exact hc P.p _ ho P.smooth t ht _ _ _ (P.projected_zero t ht v) (P.projected_zero t ht w)
  rintro ⟨b,z⟩ ⟨hb,hz⟩
  have ht : z ∈ (P.c b).target := (P.target b hb).symm ▸ hz
  have hy := (P.c b).map_target ht
  have he := P.matrix hb _ hy
  rw [(P.c b).right_inv ht] at he
  rw [he]
  exact ((F (q.symm b)).skew_density (P.c b) (P.forward b hb) (P.backward b hb) _ hy).1

variable (hq : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q q.source)
    (hj : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q.symm q.target)
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W)

include hf hj
omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ B] in
theorem projection (t : B × V) (ht : t ∈ q.target ×ˢ P.O) (v : B × V) :
    D A B f (P.p t) (D (B × V) A P.p t v) = D B B q.symm t.1 v.1 := by
  have hu := (q.open_target.prod P.fiber).mem_nhds ht
  have hp := (P.smooth.contMDiffAt hu).mdifferentiableAt (by simp)
  have hj' := (hj.contMDiffAt (q.open_target.mem_nhds ht.1)).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) Prod.fst t :=
    (ContinuousLinearMap.fst ℝ B V).differentiableAt.mdifferentiableAt
  have eq : EqOn (f ∘ P.p) (q.symm ∘ Prod.fst) (q.target ×ˢ P.O) := by
    rintro ⟨a,z⟩ ⟨ha,hz⟩
    simp only [Function.comp_apply,P.param a ha z hz,SymplecticSlice.projects]
  have e := (eq.eventuallyEq_of_mem hu).mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp t ((hf _).mdifferentiableAt (by simp)) hp,mfderiv_comp t hj' hk,
    mfderiv_eq_fderiv,show fderiv ℝ Prod.fst t = ContinuousLinearMap.fst ℝ B V
      from (ContinuousLinearMap.fst ℝ B V).fderiv] at e
  exact DFunLike.congr_fun e v

omit hf hj

def liftAt (t : B × V) (u : B) :=
  D (B × V) A P.p t (horizontal eV P.form u t)

def LiftCondition (f : X → S) (W : Subfibrations.TwoForm A X)
    (x : X) (v : B) (r : A) : Prop :=
  D A B f x r = v ∧ ∀ a, D A B f x a = 0 → val W x ![r,a] = 0

include hq hj hf hs hc

omit hf hs hc [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
private theorem injective (t : B × V) (ht : t ∈ q.target ×ˢ P.O) :
    Function.Injective (D B B q.symm t.1) :=
  Function.LeftInverse.injective (show Function.LeftInverse (D B B q (q.symm t.1))
      (D B B q.symm t.1) from by
    intro v
    have h := forward_chartInverse q hq hj _ (q.map_target ht.1) v
    unfold chartInverse at h
    rw [q.right_inv ht.1] at h
    exact h)

theorem lifts (t : B × V) (ht : t ∈ q.target ×ˢ P.O) (u : B) :
    LiftCondition f W (P.p t) (D B B q.symm t.1 u) (P.liftAt t u) := by
  have h := (P.closed hs hc).horizontal_spec ht u
  constructor
  · rw [liftAt, P.projection hj hf t ht,h.1]
  intro a ha
  obtain ⟨v,rfl⟩ := P.onto t ht a
  rw [P.projection hj hf t ht] at ha
  have hv : v.1 = 0 := P.injective hq hj t ht (ha.trans (map_zero _).symm)
  have ez : (∑ i, (Module.finBasis ℝ V).repr v.2 i • ((0, eV i) : B × V)) = v := by
    ext
    · simp [Prod.fst_sum,hv]
    · simp only [Prod.snd_sum,Prod.smul_snd]
      exact (Module.finBasis ℝ V).sum_repr _
  let T := (Graphs.Hamiltonian.bilinear (P.form t)) (horizontal eV P.form u t)
  have he : T v = 0 := by
    rw [← ez, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul,show T (0,eV j) = 0 from h.2 j,smul_zero]
  exact (plot_eval P.p t _ _).symm.trans he

theorem lift_unique (t : B × V) (ht : t ∈ q.target ×ˢ P.O) (u : B) (a : A)
    (ha : LiftCondition f W (P.p t) (D B B q.symm t.1 u) a) :
    P.liftAt t u = a := by
  obtain ⟨v,rfl⟩ := P.onto t ht a
  have hv := ha.1
  rw [P.projection hj hf t ht] at hv
  unfold liftAt
  apply congrArg (D (B × V) A P.p t)
  apply (P.closed hs hc).horizontal_iff ht u v |>.mpr
  refine ⟨P.injective hq hj t ht hv,fun j => ?_⟩
  rw [form,plot_eval]
  exact ha.2 _ ((P.projection hj hf t ht _).trans (map_zero _))

omit hq hj hf hs hc

open ClosedChart

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

omit [ChartedSpace B S] [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
theorem at_chart (hb : b ∈ q.target) (y : Y) (hy : y ∈ (P.c b).source) :
    (b,P.c b y) ∈ q.target ×ˢ P.O ∧
      P.p (b,P.c b y) = (F (q.symm b)).incl y := by
  have h : P.c b y ∈ P.O := (P.target b hb) ▸ (P.c b).map_source hy
  exact ⟨⟨hb,h⟩,(P.param b hb _ h).trans (by rw [(P.c b).left_inv hy])⟩

include hs hc
theorem weight_integral (hb : b ∈ q.target) :
    Integrable (P.weight ∘ (F (q.symm b)).incl) (F (q.symm b)).measure ∧
      (∫ y, P.weight ((F (q.symm b)).incl y) ∂(F (q.symm b)).measure) =
        (((Module.finrank ℝ V / 2)).factorial : ℝ) * mass eV P.form P.cutoff (Module.finBasis ℝ V).addHaar b := by
  have h := (P.closed hs hc).integrand_regular P.compact P.inside P.cutoff_reg P.cutoff_zero hb
  refine (F (q.symm b)).transfer (P.c b) (P.forward b hb) (P.backward b hb) _
    (fun z => (P.cutoff * density eV P.form) (b,z)) h.1
    (P.compact.of_isClosed_subset (isClosed_tsupport _) h.2) ?_ ?_ ?_
  · rw [P.target b hb]
    exact h.2.trans P.inside
  · intro y hy
    by_contra hn
    exact hy (P.support b hb y (subset_tsupport _ hn)).1
  intro y hy
  have a := P.at_chart hb y hy
  rw [Pi.mul_apply,cutoff,indicator_of_mem a.1,Function.comp_apply,a.2,FiberTransport.density,P.matrix hb y hy]
  rfl

include hq hj hf
theorem weight_derivative (hb : b ∈ q.target) (u : B)
    (R : Y → A) (hr : ∀ y, LiftCondition f W ((F (q.symm b)).incl y) (D B B q.symm b u) (R y)) :
    Integrable (fun y => D A ℝ P.weight ((F (q.symm b)).incl y) (R y)) (F (q.symm b)).measure ∧
      (∫ y, D A ℝ P.weight ((F (q.symm b)).incl y) (R y) ∂(F (q.symm b)).measure) =
        (((Module.finrank ℝ V / 2)).factorial : ℝ) * ∫ z, variation eV P.form P.cutoff u b z ∂(Module.finBasis ℝ V).addHaar := by
  have h := (P.closed hs hc).variation_regular P.compact P.inside P.cutoff_reg P.cutoff_zero hb u
  refine (F (q.symm b)).transfer (P.c b) (P.forward b hb) (P.backward b hb) _
    (variation eV P.form P.cutoff u b) h.1
    (P.compact.of_isClosed_subset (isClosed_tsupport _) h.2) ?_ ?_ ?_
  · rw [P.target b hb]
    exact h.2.trans P.inside
  · intro y hy
    have hn : (F (q.symm b)).incl y ∉ tsupport P.weight := fun ht => hy (P.support b hb y ht).1
    have hg : P.weight =ᶠ[𝓝 ((F (q.symm b)).incl y)] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hn
    have he := hg.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ))
    rw [mfderiv_const] at he
    exact DFunLike.congr_fun he (R y)
  intro y hy
  have a := P.at_chart hb y hy
  rw [variation,FiberTransport.density,P.matrix hb y hy]
  apply congrArg (· * _)
  let t := (b,P.c b y)
  have e := P.lift_unique hq hj hf hs hc t a.1 u (R y)
    (by rw [show P.p t = _ from a.2]; exact hr y)
  have ho := q.open_target.prod P.fiber
  have he : P.cutoff =ᶠ[𝓝 t] P.weight ∘ P.p :=
    (ho.eventually_mem a.1).mono fun _ ht => indicator_of_mem ht _
  have d := he.mfderiv_eq (I := 𝓘(ℝ,B × V)) (I' := 𝓘(ℝ))
  rw [mfderiv_eq_fderiv, mfderiv_comp t ((P.regular _).mdifferentiableAt (by simp))
    ((P.smooth.contMDiffAt (ho.mem_nhds a.1)).mdifferentiableAt (by simp))] at d
  have ha : fderiv ℝ P.cutoff t (horizontal eV P.form u t) =
      D A ℝ P.weight (P.p t) (P.liftAt t u) :=
    DFunLike.congr_fun d (horizontal eV P.form u t)
  rw [e, show P.p t = _ from a.2] at ha
  exact ha

omit hq hj hf hs hc

end RelativePatch

/-- A finite family of relative boxes with smooth weights summing
to one over the base chart. -/
structure RelativeCover (F : ∀ s, SymplecticSlice V Y f s W) (q : OpenPartialHomeomorph S B) where
  count : ℕ
  patch : Fin count → RelativePatch F q
  forward : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q q.source
  backward : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ q.symm q.target
  partition : ∀ x, f x ∈ q.source → ∑ i, (patch i).weight x = 1

namespace RelativeCover
open RelativePatch FiberTransport.ClosedChart

variable [FiniteDimensional ℝ B] (C : RelativeCover F q) {b : B}
    (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W)

include hf

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
theorem cancel (x : X) (hx : f x ∈ q.source) (v : TangentSpace 𝓘(ℝ,A) x) :
    ∑ i, D A ℝ (C.patch i).weight x v = 0 := by
  let w (i : Fin C.count) := (C.patch i).weight
  have d (i) : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ) (w i) x :=
    ((C.patch i).regular x).mdifferentiableAt (by simp)
  have h (t : Finset (Fin C.count)) :
      MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ) (∑ i ∈ t, w i) x ∧
      mvfderiv 𝓘(ℝ,A) (∑ i ∈ t, w i) x v =
        ∑ i ∈ t, mvfderiv 𝓘(ℝ,A) (w i) x v := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty,mvfderiv_zero,zero_apply]
      exact ⟨mdifferentiableAt_const,trivial⟩
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,mvfderiv_add (d i) ih.1,add_apply,ih.2]
      exact ⟨(d i).add ih.1,rfl⟩
  have he : (∑ i, w i) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [(q.open_source.preimage hf.continuous).eventually_mem hx] with y hy
    rw [Finset.sum_apply]
    exact C.partition y hy
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,A)) (I' := 𝓘(ℝ))
  rw [mfderiv_const] at hd
  exact (h Finset.univ).2.symm.trans (DFunLike.congr_fun hd v)

include C hs hc

theorem exists_lift (hb : b ∈ q.target) (u : B) (y : Y) :
    ∃ r, LiftCondition f W ((F (q.symm b)).incl y) (D B B q.symm b u) r := by
  let x := (F (q.symm b)).incl y
  have hx : f x ∈ q.source := by rw [show f x = _ from (F _).projects y]; exact q.map_target hb
  have hw : ∃ i, (C.patch i).weight x ≠ 0 := by
    by_contra! he
    have h := C.partition x hx
    simp [he] at h
  obtain ⟨i,hi⟩ := hw
  let P := C.patch i
  have hy := (P.support b hb y (subset_tsupport _ hi)).1
  have a := P.at_chart hb y hy
  have l := P.lifts C.forward C.backward hf hs hc _ a.1 u
  rw [a.2] at l
  exact ⟨_,l⟩

variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [CompactSpace Y]

def localMass (P : RelativePatch F q) :=
  mass eV P.form P.cutoff (Module.finBasis ℝ V).addHaar

omit hf in
theorem decompose (hb : b ∈ q.target) :
    (F (q.symm b)).volume =
      (((Module.finrank ℝ V / 2)).factorial : ℝ) * ∑ i, localMass (C.patch i) b := by
  let G := F (q.symm b)
  have := G.finite
  have h (i) := (C.patch i).weight_integral hs hc hb
  have ha (y : Y) : (1 : ℝ) = ∑ i, (C.patch i).weight (G.incl y) :=
    (C.partition _ (by rw [G.projects]; exact q.map_target hb)).symm
  have he : G.volume = ∫ _ : Y, (1 : ℝ) ∂G.measure := by
    rw [integral_const,smul_eq_mul,mul_one]; rfl
  rw [he, show (fun _ : Y => (1 : ℝ)) =
    (fun y => ∑ i, (C.patch i).weight (G.incl y)) from funext ha,
    integral_finsetSum _ (fun i _ => show Integrable (fun y => (C.patch i).weight (G.incl y))
      G.measure from (h i).1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).2

/-- Closedness implies that the differential of the actual exterior
power volume vanishes throughout the base chart. -/
theorem derivative (hb : b ∈ q.target) :
    DifferentiableAt ℝ (fun t => (F (q.symm t)).volume) b ∧
    fderiv ℝ (fun t => (F (q.symm t)).volume) b = 0 := by
  let G := F (q.symm b)
  let r := (((Module.finrank ℝ V / 2)).factorial : ℝ)
  let g (i : Fin C.count) := localMass (C.patch i)
  have h (i) := ((C.patch i).closed hs hc).transport (C.patch i).compact (C.patch i).inside
    (C.patch i).cutoff_reg (C.patch i).cutoff_zero (Module.finBasis ℝ V).addHaar hb
  have hd (i : Fin C.count) : DifferentiableAt ℝ (g i) b := (h i).1
  have he : (fun t => (F (q.symm t)).volume) =ᶠ[𝓝 b] fun t => r * ∑ i, g i t :=
    (q.open_target.eventually_mem hb).mono fun _ ht => C.decompose hs hc ht
  have d := ((HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (hd i).hasFDerivAt)).const_mul r).congr_of_eventuallyEq he
  refine ⟨d.differentiableAt,?_⟩
  rw [d.fderiv]
  ext u
  rw [smul_apply,smul_eq_mul,sum_apply,Finset.mul_sum,zero_apply]
  choose R hr using C.exists_lift hf hs hc hb u
  have e (i) := (C.patch i).weight_derivative C.forward C.backward hf hs hc hb u R hr
  let a (i : Fin C.count) (y : Y) := D A ℝ (C.patch i).weight (G.incl y) (R y)
  have eq (i : Fin C.count) : r * fderiv ℝ (g i) b u = ∫ y, a i y ∂G.measure :=
    (congrArg (r * ·) ((h i).2 u)).trans (e i).2.symm
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun i _ => show Integrable (a i) G.measure from (e i).1)]
  have hz (y : Y) : ∑ i, a i y = 0 :=
    C.cancel hf _ (by rw [G.projects];exact q.map_target hb) (R y)
  simp [hz]

theorem near (h : s ∈ q.source) :
    ∀ᶠ t in 𝓝 s, (F t).volume = (F s).volume := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp q.open_target (q s) (q.map_source h)
  obtain ⟨v,hv⟩ := Metric.isOpen_ball.exists_is_const_of_fderiv_eq_zero
    (convex_ball (q s) r).isPreconnected
    (fun t ht => (C.derivative hf hs hc (sub ht)).1.differentiableWithinAt)
    (fun t ht => (C.derivative hf hs hc (sub ht)).2)
  have he := hv _ (Metric.mem_ball_self hr)
  rw [q.left_inv h] at he
  filter_upwards [q.open_source.eventually_mem h,
    (q.continuousAt h).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with t ht ht'
  have e := hv (q t) ht'
  rw [q.left_inv ht] at e
  exact e.trans he.symm

end RelativeCover

variable [FiniteDimensional ℝ B] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [CompactSpace Y]

/-- Finite relative boxes with a partition of unity are needed only
near each base point. No assumption on a global trivialization. -/
def HasRelativeCovers (F : ∀ s, SymplecticSlice V Y f s W) : Prop :=
  ∀ s : S, ∃ q : OpenPartialHomeomorph S B, s ∈ q.source ∧ Nonempty (RelativeCover F q)

theorem volume_locally_constant_of_mixed (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : Subfibrations.SmoothTwo W) (hc : Graphs.MixedClosed (B × V) B f W)
    (h : HasRelativeCovers (B := B) F) :
    IsLocallyConstant (fun s => (F s).volume) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  obtain ⟨q,hq,⟨C⟩⟩ := h s
  exact C.near hf hs hc hq

theorem volume_locally_constant (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : Subfibrations.SmoothTwo W) (hc : Subfibrations.ClosedTwo W)
    (h : HasRelativeCovers (B := B) F) :
    IsLocallyConstant (fun s => (F s).volume) :=
  volume_locally_constant_of_mixed hf hs (by
    intro p U hU hp x hx u v w _ _
    rw [(smooth_closed_plot hs hc hU hp).2 x hx]
    rfl) h

theorem volume_constant [PreconnectedSpace S] (hf : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ f)
    (hs : Subfibrations.SmoothTwo W) (hc : Subfibrations.ClosedTwo W)
    (h : HasRelativeCovers (B := B) F) (s t : S) :
    (F s).volume = (F t).volume :=
  (volume_locally_constant hf hs hc h).apply_eq_of_preconnectedSpace s t

end NonlinearBKNMorphism.Coupling.Global

namespace NonlinearBKNMorphism.Coupling.Global


open Bochner MetricTensor MeasureTheory Set Filter
open scoped Topology ContDiff Manifold

variable {A B V X S Y : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
    [TopologicalSpace X] [ChartedSpace A X] [TopologicalSpace S] [ChartedSpace B S]
    [TopologicalSpace Y] [ChartedSpace V Y]
    [FiniteDimensional ℂ V] [IsManifold 𝓘(ℂ,V) 1 Y]
    {f : X → S} {s : S} {W : Subfibrations.TwoForm A X}

local instance volumeCurvedSmooth : IsManifold 𝓘(ℝ,V) ∞ Y := Graphs.realBaseSmooth V Y
local instance volumeCurvedRank : FiniteDimensional ℝ V := Module.Finite.trans (R := ℝ) ℂ V



variable [FiniteDimensional ℝ B] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [CompactSpace Y]

variable [Nonempty Y] [PreconnectedSpace S] {L : X → B →L[ℝ] A} {M : X → TwoForm B}

/-- Remark 4.7 with the single positive normalization read off at any
chosen base point. The measure and both exterior powers are computed
from the given two-form. -/
theorem minimal_coupling_constant_mean (P : Submersion A B V f)
    (hs : Subfibrations.SmoothTwo W) (hc : Subfibrations.ClosedTwo W)
    (orth : ∀ x a v, D A B f x v = 0 → val W x ![L x a,v] = 0)
    (hL : Subfibrations.SmoothTwo (total A f (block W L)))
    (hM : Subfibrations.SmoothTwo (total A f M))
    (cover : HamiltonianCover V f W L M)
    (F : ∀ s, FiberSlice V Y f s W) (mean : ∀ s, (F s).MeanZero M)
    (atlas : HasRelativeCovers (B := B) (fun t => (F t).toSymplecticSlice)) (s₀ : S) :
    0 < (F s₀).volume ∧ (∀ s, (F s).volume = (F s₀).volume) ∧
    ∃! ζ : Subfibrations.TwoForm B S, Subfibrations.SmoothTwo ζ ∧
      (∀ x u v, val W x ![L x u,L x v] + M x ![u,v] = val ζ (f x) ![u,v]) ∧
      ∀ s u v, val ζ s ![u,v] = (F s₀).volume⁻¹ * (F s).mixedPush L u v ∧
        val ζ s ![u,v] = (((Module.finrank ℂ V : ℝ) + 1) * (F s₀).volume)⁻¹ *
          (F s).powerPush L u v := by
  have h (s : S) : (F s).volume = (F s₀).volume := by
    rw [← (F s).toSymplecticSlice_volume, ← (F s₀).toSymplecticSlice_volume]
    exact volume_constant P.smooth hs hc atlas s s₀
  obtain ⟨ζ,⟨hζ,e⟩,uniq⟩ := minimal_coupling P hs hc orth hL hM cover
  refine ⟨(F s₀).volume_pos,h,ζ,⟨hζ,e,?_⟩,fun η hη => uniq η ⟨hη.1,hη.2.1⟩⟩
  intro s u v
  rw [← h s]
  exact (F s).correction L P.smooth orth (mean s) e u v

end NonlinearBKNMorphism.Coupling.Global

