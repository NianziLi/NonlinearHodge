import ComplexFiberBundle.Geometry.Mabuchi.OrbitConnection
import ComplexFiberBundle.Geometry.Mabuchi.CompactTests
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit KillingAtOrigin
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

open FrameComparison
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

namespace KillingVariation
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : ℕ} (B : MetricAtlas d μ)
  (R : P.RealForm K) (m : MetricTensor P K)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Derivative along an affine source line in any local source chart. -/
def speed (q : D → G ⧸ K) (x v : D) : P.lie K :=
  Classical.epsilon (fun V => QuotientVelocity R (fun s : ℝ => q (x + s • v)) V)

/-- The variation is the identity outside the support of χ. -/
def deform (L : P.Exponential) (Z : E) (χ : D → ℝ) (q : D → G ⧸ K)
    (t : ℝ) (x : D) : G ⧸ K :=
  left (L.exp ((t * χ x) • Z)) (q x)

omit [IsScalarTower ℝ ℂ E] [NormedAddCommGroup D] [NormedSpace ℝ D] in
lemma deform_fixed (L : P.Exponential) (Z : E) (χ : D → ℝ) (q : D → G ⧸ K)
    (t : ℝ) (x : D) (h : t * χ x = 0) : deform L Z χ q t x = q x := by
  have he : L.exp ((0:ℝ) • Z) = 1 := (L.tangent Z).start
  rw [deform,h,he,left,one_mul,project_rep]

lemma fundamental_smul (r : ℝ) (Z : E) (q : G ⧸ K) :
    fundamental R (r • Z) q = r • fundamental R Z q := by
  exact map_smul ((dProject R (rep q)).comp
    ((P.ad (rep q)⁻¹).restrictScalars ℝ).toLinearMap) r Z

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
lemma deform_time (L : P.Exponential) (Z : E) (χ : D → ℝ) (q : D → G ⧸ K)
    (x : D) :
    QuotientVelocity R (fun t => deform L Z χ q t x)
      (χ x • fundamental R Z (q x)) := by
  have hc : P.Curve (fun t : ℝ => L.exp ((t * χ x) • Z)) (χ x • Z) := by
    simpa only [smul_smul] using L.tangent (χ x • Z)
  have hf : fundamental R (χ x • Z) (q x) = χ x • fundamental R Z (q x) := by
    exact fundamental_smul R _ _ _
  rw [← hf]
  exact fundamental_velocity R hc (q x)

omit [IsTopologicalGroup G] [IsScalarTower ℝ ℂ E] in
lemma line_plot {q : D → G ⧸ K} {x : D} (hq : P.PlotAt q x) (v : D) :
    P.PlotAt (fun t : ℝ => q (x+t • v)) 0 := by
  let l := fun t : ℝ => x + t • v
  have hl : ContDiffAt ℝ ∞ l 0 := contDiffAt_const.add
    (contDiffAt_id.smul contDiffAt_const)
  have he : l 0 = x := by simp [l]
  obtain ⟨s,hs,hq'⟩ := (show P.PlotAt q (l 0) by rwa [he])
  exact ⟨s ∘ l, ⟨hs.1.comp hl.continuousAt,hs.2.comp _ hl⟩,
      hl.continuousAt.eventually hq'⟩

lemma speed_spec {q : D → G ⧸ K} {x : D} (hq : P.PlotAt q x) (v : D) :
    QuotientVelocity R (fun t : ℝ => q (x+t • v)) (speed R q x v) :=
  Classical.epsilon_spec (plot_velocity R (line_plot hq v))

lemma action_speed {q : ℝ → G ⧸ K} {W : P.lie K}
    (hq : QuotientVelocity R q W) {c : ℝ → G} {X : E} (hc : P.Curve c X) :
    QuotientVelocity R (fun t => left (c t) (q t)) (W + fundamental R X (q 0)) := by
  obtain ⟨a,s,U,hs,he,rfl⟩ := hq
  rw [lifted_start hs he,fundamental_project,add_comm,← map_add]
  refine ⟨a,fun t => c t * s t,_,?_,?_,rfl⟩
  · simpa only [inv_inv,mul_assoc,mul_inv_cancel_left] using (hc.conj a⁻¹).mul hs
  · filter_upwards [he] with t ht
    rw [ht,left_project]

lemma deform_space (L : P.Exponential) (Z : E) {χ : D → ℝ} {q : D → G ⧸ K}
    {x : D} (hq : P.PlotAt q x) (hχ : DifferentiableAt ℝ χ x) (t : ℝ) (v : D) :
    QuotientVelocity R (fun s : ℝ => deform L Z χ q t (x+s • v))
      (dLeft R (L.exp ((t * χ x) • Z)) (q x)
        (speed R q x v + (t * fderiv ℝ χ x v) • fundamental R Z (q x))) := by
  let u := fun s : ℝ => t * (χ (x+s • v) - χ x)
  have hu : HasDerivAt u (t * fderiv ℝ χ x v) 0 :=
    ((dirHas hχ v).sub_const (χ x)).const_mul t
  have h0 : u 0 = 0 := by simp [u]
  have hc : P.Curve (fun s => L.exp (u s • Z)) ((t * fderiv ℝ χ x v) • Z) := by
    have h : P.Curve (fun r : ℝ => L.exp (r • Z)) Z := L.tangent Z
    have hh : HasDerivAt (fun r : ℝ => P.e (L.exp (r • Z))) Z (u 0) := by
      rw [h0]; exact h.speed
    exact ⟨by rw [h0];exact h.start,
      (show ContinuousAt (fun r : ℝ => L.exp (r • Z)) (u 0) by rw [h0];exact h.cont).comp
        hu.continuousAt, hh.scomp 0 hu⟩
  let a := L.exp ((t * χ x) • Z)
  have ht := velocity_left (action_speed R (speed_spec R hq v) hc) a
  have he : (fun s => left a (left (L.exp (u s • Z)) (q (x+s • v)))) =
      fun s => deform L Z χ q t (x+s • v) := by
    funext s
    have hsu : t * χ (x+s • v) = t * χ x + u s := by dsimp only [u];ring
    rw [deform,hsu,L.add_time]
    unfold left
    rw [mul_assoc]
    exact left_project K a (L.exp (u s • Z) * rep (q (x+s • v)))
  have hf : fundamental R ((t * fderiv ℝ χ x v) • Z) (q x) =
      (t * fderiv ℝ χ x v) • fundamental R Z (q x) := by
    exact fundamental_smul R _ _ _
  rw [he,h0,show L.exp ((0:ℝ) • Z) = 1 from (L.tangent Z).start,zero_smul,add_zero,
    show left 1 (q x) = q x by rw [left,one_mul,project_rep],hf] at ht
  exact ht

def gram (q : D → G ⧸ K) (x v w : D) : ℝ :=
  m (q x) (speed R q x v) (speed R q x w)

def current (q : D → G ⧸ K) (Z : E) (v x : D) : ℝ :=
  m (q x) (speed R q x v) (fundamental R Z (q x))

def energy (i : S) (q : Rn d → G ⧸ K) (z : Rn d) : ℝ :=
  ∑ a, ∑ b, B.g i z a b * ((2:ℝ)⁻¹ * gram R m q z (unitVec a) (unitVec b))

def flux (q : Rn d → G ⧸ K) (Z : E) (χ : Rn d → ℝ) : Current S d :=
  fun i a z => ∑ b, B.coefficient i a b z * (χ z * current R m q Z (unitVec b) z)

end KillingVariation

namespace KillingVariation
variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {Ω : Forms n Y} {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : ℕ} (B : MetricAtlas d μ)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
lemma speed_eq (I : Induced A Ω R) {q : D → G ⧸ A.stabilizer Ω} {x v : D}
    {W : P.lie (A.stabilizer Ω)} (h : QuotientVelocity R (fun t : ℝ => q (x+t • v)) W) :
    speed R q x v = W :=
  velocity_unique I (Classical.epsilon_spec ⟨W,h⟩) h

lemma gram_formula (I : Induced A Ω R) (L : P.Exponential) (Z : E)
    {χ : D → ℝ} {q : D → G ⧸ A.stabilizer Ω}
    {x : D} (hq : P.PlotAt q x) (hχ : DifferentiableAt ℝ χ x) (t : ℝ) (v w : D) :
    gram R I.m (deform L Z χ q t) x v w =
        gram R I.m q x v w +
        t * (fderiv ℝ χ x v * current R I.m q Z w x +
          fderiv ℝ χ x w * current R I.m q Z v x) +
        t ^ 2 * (fderiv ℝ χ x v * fderiv ℝ χ x w *
          I.m (q x) (fundamental R Z (q x)) (fundamental R Z (q x))) := by
  have he (u : D) := speed_eq I (q := deform L Z χ q t) (x := x) (v := u)
    (deform_space R L Z hq hχ t u)
  unfold gram current
  rw [he,he,deform,I.invariant]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [I.symmetric _ (fundamental R Z (q x)) (speed R q x w)]
  ring

lemma gram_deriv (I : Induced A Ω R) (L : P.Exponential) (Z : E)
    {χ : D → ℝ} {q : D → G ⧸ A.stabilizer Ω}
    {x : D} (hq : P.PlotAt q x) (hχ : DifferentiableAt ℝ χ x) (v w : D) :
    HasDerivAt (fun t => gram R I.m (deform L Z χ q t) x v w)
      (fderiv ℝ χ x v * current R I.m q Z w x +
          fderiv ℝ χ x w * current R I.m q Z v x) 0 := by
  have ht (a b c : ℝ) : HasDerivAt (fun t : ℝ => a + t * b + t ^ 2 * c) b 0 := by
    simpa [Pi.add_def] using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).add
      (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const c)
  simp only [gram_formula I L Z hq hχ]
  exact ht _ _ _

lemma energy_deriv (I : Induced A Ω R) (L : P.Exponential) (Z : E)
    {χ : Rn d → ℝ} {q : Rn d → G ⧸ A.stabilizer Ω}
    {z : Rn d} (hq : P.PlotAt q z) (hχ : DifferentiableAt ℝ χ z) (i : S) :
    HasDerivAt (fun t => energy B R I.m i (deform L Z χ q t) z)
      (∑ a, ∑ b, B.g i z a b * ((2:ℝ)⁻¹ *
        (fderiv ℝ χ z (unitVec a) * current R I.m q Z (unitVec b) z +
         fderiv ℝ χ z (unitVec b) * current R I.m q Z (unitVec a) z))) 0 := by
  exact dSum (fun a => dSum (fun b =>
    ((gram_deriv I L Z hq hχ (unitVec a) (unitVec b)).const_mul ((2:ℝ)⁻¹)).const_mul
      (B.g i z a b)))

end KillingVariation
end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit KillingAtOrigin
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

open FrameComparison
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

namespace KillingVariation
variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {Ω : Forms n Y} {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : ℕ} (B : MetricAtlas d μ)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]


def logSpeed (P : LieChart G E) (x : D → E) (v y : D) :=
  fderiv ℝ (delta P) (x y,x y) (0,fderiv ℝ x y v)

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
lemma local_speed (I : Induced A Ω R) {q : D → G ⧸ A.stabilizer Ω} {z : D}
    {s : D → G} (hs : P.SmoothLiftAt s z)
    (he : q =ᶠ[𝓝 z] fun y => project (A.stabilizer Ω) (s y)) :
    let x := fun y => P.e ((s z)⁻¹ * s y)
    ∀ᶠ y in 𝓝 z, ∀ v : D, speed R q y v = dProject R (s y) (logSpeed P x v y) := by
  let x := fun y => P.e ((s z)⁻¹ * s y)
  have hx : ContDiffAt ℝ ∞ x z := hs.2
  have hx0 : x z = 0 := by simp only [x,inv_mul_cancel,P.centre]
  have hc : ContinuousAt (fun y => (s z)⁻¹ * s y) z := continuousAt_const.mul hs.1
  have h0 : (s z)⁻¹ * s z ∈ P.e.source := by rw [inv_mul_cancel];exact P.one_mem
  have hm : (fun y => P.e.symm (x y)) =ᶠ[𝓝 z] fun y => (s z)⁻¹ * s y := by
    filter_upwards [hc (P.e.open_source.mem_nhds h0)] with y hy
    exact P.e.left_inv hy
  have hr : ∀ᶠ y in 𝓝 z, x y ∈ P.e.target :=
    hx.continuousAt (P.e.open_target.mem_nhds (hx0.symm ▸ P.zero_mem))
  have ht : Tendsto (fun y => (x y,x y)) (𝓝 z) (𝓝 (0,0)) := by
    simpa only [ContinuousAt,hx0] using hx.continuousAt.prodMk hx.continuousAt
  filter_upwards [he.eventuallyEq_nhds,hm.eventuallyEq_nhds,hr,near_diff hx,
      ht.eventually (near_diff (delta_smooth P))] with y hq hm' hy hd hδ
  have hs' : ContinuousAt s y := by
    have h : ContinuousAt (fun w => s z * P.e.symm (x w)) y :=
      continuousAt_const.mul ((P.e.symm.continuousAt hy).comp hd.continuousAt)
    apply h.congr_of_eventuallyEq
    filter_upwards [hm'] with w hw
    rw [hw,mul_inv_cancel_left]
  intro v
  let l := fun t : ℝ => y+t • v
  have hℓ : ContinuousAt l 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hl : l 0 = y := by simp [l]
  have ht' : Tendsto l (𝓝 0) (𝓝 y) := hl ▸ hℓ.tendsto
  apply speed_eq I
  refine ⟨s y,s ∘ l,logSpeed P x v y,⟨by rw [Function.comp_apply,hl,inv_mul_cancel],
    continuousAt_const.mul ((show ContinuousAt s (l 0) by rwa [hl]).comp hℓ),?_⟩,ht'.eventually hq,rfl⟩
  have hn : DifferentiableAt ℝ (delta P) (x y,x (l 0)) := by rw [hl];exact hδ
  have hh := hn.hasFDerivAt.comp_hasDerivAt 0
    (pair_speed (hasDerivAt_const (0:ℝ) (x y)) (dirHas hd v))
  rw [hl] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [ht'.eventually hm'] with t h
  change P.e ((s y)⁻¹ * s (l t)) = P.e ((P.e.symm (x y))⁻¹ * P.e.symm (x (l t)))
  rw [h,show P.e.symm (x y) = (s z)⁻¹ * s y from hm'.self_of_nhds,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E] in
lemma speed_add (I : Induced A Ω R) {q : D → G ⧸ A.stabilizer Ω} {z : D}
    (hq : P.PlotAt q z) (v w : D) :
    speed R q z (v+w) = speed R q z v + speed R q z w := by
  obtain ⟨s,hs,he⟩ := hq
  have hh := (local_speed I hs he).self_of_nhds
  rw [hh,hh,hh]
  simp only [logSpeed,map_add]
  rw [show ((0:E),fderiv ℝ (fun y => P.e ((s z)⁻¹ * s y)) z v +
        fderiv ℝ (fun y => P.e ((s z)⁻¹ * s y)) z w) =
      ((0:E),fderiv ℝ (fun y => P.e ((s z)⁻¹ * s y)) z v) +
        ((0:E),fderiv ℝ (fun y => P.e ((s z)⁻¹ * s y)) z w) by
      apply Prod.ext <;> simp,map_add,map_add]

private def contLin {V : Type*} {W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V →ₗ[ℝ] W) : V →L[ℝ] W :=
  ⟨f,f.continuous_of_finiteDimensional⟩

private def contBil {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  contLin (show V →ₗ[ℝ] V →L[ℝ] ℝ from
    { toFun := fun x => contLin (B x)
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        exact DFunLike.congr_fun (map_add B x y) z
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro z
        exact DFunLike.congr_fun (map_smul B r x) z })

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℂ E] in
lemma current_smooth (I : Induced A Ω R) {q : D → G ⧸ A.stabilizer Ω} {z : D}
    (hq : P.PlotAt q z) (Z : E) (v : D) :
    ContDiffAt ℝ ∞ (current R I.m q Z v) z := by
  obtain ⟨s,hs,he⟩ := hq
  let g := s z
  let x := fun y => P.e (g⁻¹ * s y)
  let W := P.ad g⁻¹ Z
  have hx : ContDiffAt ℝ ∞ x z := hs.2
  have hx0 : x z = 0 := by simp only [x,g,inv_mul_cancel,P.centre]
  have hc : ContinuousAt (fun y => g⁻¹ * s y) z := continuousAt_const.mul hs.1
  have h0 : g⁻¹ * s z ∈ P.e.source := by rw [show g = s z from rfl,inv_mul_cancel];exact P.one_mem
  have hm : ∀ᶠ y in 𝓝 z, P.e.symm (x y) = g⁻¹ * s y := by
    filter_upwards [hc (P.e.open_source.mem_nhds h0)] with y hy
    exact P.e.left_inv hy
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (delta P)) (x z,x z) := by
    rw [hx0]
    exact (delta_smooth P).fderiv_right (by simp)
  have hv : ContDiffAt ℝ ∞ (logSpeed P x v) z :=
    (hd.comp z (hx.prodMk hx)).clm_apply (contDiffAt_const.prodMk
      ((hx.fderiv_right (by simp)).clm_apply contDiffAt_const))
  have ha : ContDiffAt ℝ ∞ (chartAdInv P W) (x z) := by
    rw [hx0]
    exact (chartAdInv_smooth P W).restrict_scalars ℝ
  let B := contBil (I.m (project (A.stabilizer Ω) 1))
  let J := contLin (dProject R 1)
  have hB := B.contDiff.contDiffAt.comp z (J.contDiff.contDiffAt.comp z hv)
  have hJ := J.contDiff.contDiffAt.comp z (ha.comp z hx)
  apply (hB.clm_apply hJ).congr_of_eventuallyEq
  filter_upwards [he,hm,local_speed I hs he] with y he' hy hV
  have hw : P.ad (s y)⁻¹ Z = chartAdInv P W (x y) := by
    rw [chartAdInv,hy,mul_inv_rev,inv_inv]
    dsimp only [W]
    rw [← P.ad_mul,mul_assoc,mul_inv_cancel,mul_one]
  rw [current,hV,he',fundamental_project,hw]
  have hh := I.invariant (s y) (project (A.stabilizer Ω) 1)
    (dProject R 1 (logSpeed P x v y)) (dProject R 1 (chartAdInv P W (x y)))
  simp only [left_project,dLeft_project,mul_one] at hh
  exact hh

lemma current_diag (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {q : D → G ⧸ A.stabilizer Ω} {z : D}
    (hq : ∀ᶠ y in 𝓝 z, P.PlotAt q y)
    (Z : E) (v : D) {b : P.lie (A.stabilizer Ω)}
    (hb : OrbitAcceleration R I.m (fun t : ℝ => q (z+t • v)) b) :
    fderiv ℝ (current R I.m q Z v) z v = I.m (q z) b (fundamental R Z (q z)) := by
  let p := fun t : ℝ => q (z+t • v)
  let V := fun t : ℝ => speed R q (z+t • v) v
  have hl : Tendsto (fun t : ℝ => z+t • v) (𝓝 0) (𝓝 z) := by
    simpa only [ContinuousAt,zero_smul,add_zero] using
      (show ContinuousAt (fun t : ℝ => z+t • v) 0 from
        continuousAt_const.add (continuousAt_id.smul continuousAt_const))
  have hv : ∀ᶠ s in 𝓝 (0:ℝ), QuotientVelocity R (fun t => p (s+t)) (V s) := by
    filter_upwards [hl.eventually hq] with s hs
    simp only [p,add_smul,← add_assoc]
    exact speed_spec R hs v
  have ht := (momentum_acceleration_iff h M I (line_plot hq.self_of_nhds v) hv b).mpr hb Z
  simp only [zero_smul,add_zero] at ht
  exact (dirHas ((current_smooth I hq.self_of_nhds Z v).differentiableAt (by simp)) v).unique ht

lemma current_cross (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {q : D → G ⧸ A.stabilizer Ω} {z : D}
    (hq : ∀ᶠ y in 𝓝 z, P.PlotAt q y)
    (Z : E) (v w : D) {Q : D → P.lie (A.stabilizer Ω)}
    (hQ : ∀ v, OrbitAcceleration R I.m (fun t : ℝ => q (z+t • v)) (Q v)) :
    fderiv ℝ (current R I.m q Z w) z v + fderiv ℝ (current R I.m q Z v) z w =
      I.m (q z) (Q (v+w) - Q v - Q w) (fundamental R Z (q z)) := by
  have he : current R I.m q Z (v+w) =ᶠ[𝓝 z]
      (current R I.m q Z v + current R I.m q Z w) := by
    filter_upwards [hq] with y hy
    simp only [current,speed_add I hy,map_add,LinearMap.add_apply,Pi.add_apply]
  have hd (u : D) := (current_smooth I hq.self_of_nhds Z u).differentiableAt (by simp)
  have hdg (u : D) := current_diag h M I hq Z u (hQ u)
  have hh := hdg (v+w)
  rw [he.fderiv_eq,fderiv_add (hd v) (hd w),add_apply,
      map_add,map_add,hdg v,hdg w] at hh
  rw [map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,← hh]
  ring
omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℂ E] [ConnectedSpace Y] in
lemma killing_norm_smooth (I : Induced A Ω R) {q : D → G ⧸ A.stabilizer Ω} {z : D}
    (hq : P.PlotAt q z) (Z : E) :
    ContDiffAt ℝ ∞ (fun y => I.m (q y) (fundamental R Z (q y)) (fundamental R Z (q y))) z := by
  obtain ⟨s,hs,he⟩ := hq
  let g := s z
  let x := fun y => P.e (g⁻¹ * s y)
  let W := P.ad g⁻¹ Z
  have hx : ContDiffAt ℝ ∞ x z := hs.2
  have hx0 : x z = 0 := by simp only [x,g,inv_mul_cancel,P.centre]
  have hc : ContinuousAt (fun y => g⁻¹ * s y) z := continuousAt_const.mul hs.1
  have h0 : g⁻¹ * s z ∈ P.e.source := by rw [show g = s z from rfl,inv_mul_cancel];exact P.one_mem
  have hm : ∀ᶠ y in 𝓝 z, P.e.symm (x y) = g⁻¹ * s y := by
    filter_upwards [hc (P.e.open_source.mem_nhds h0)] with y hy
    exact P.e.left_inv hy
  have ha : ContDiffAt ℝ ∞ (chartAdInv P W) (x z) := by
    rw [hx0]
    exact (chartAdInv_smooth P W).restrict_scalars ℝ
  let B := contBil (I.m (project (A.stabilizer Ω) 1))
  let J := contLin (dProject R 1)
  have hJ := J.contDiff.contDiffAt.comp z (ha.comp z hx)
  have hB := B.contDiff.contDiffAt.comp z hJ
  apply (hB.clm_apply hJ).congr_of_eventuallyEq
  filter_upwards [he,hm] with y he' hy
  have hw : P.ad (s y)⁻¹ Z = chartAdInv P W (x y) := by
    rw [chartAdInv,hy,mul_inv_rev,inv_inv]
    dsimp only [W]
    rw [← P.ad_mul,mul_assoc,mul_inv_cancel,mul_one]
  rw [he',fundamental_project,hw]
  have hh := I.invariant (s y) (project (A.stabilizer Ω) 1)
    (dProject R 1 (chartAdInv P W (x y))) (dProject R 1 (chartAdInv P W (x y)))
  simp only [left_project,dLeft_project,mul_one] at hh
  exact hh


end KillingVariation
end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit KillingAtOrigin
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

open FrameComparison
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

namespace KillingVariation
variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {Ω : Forms n Y} {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : ℕ} (B : MetricAtlas d μ)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]


/-- The local version of the intrinsic tension before specializing to the
center of the source chart. -/
def traceAt {V : Type*} [AddCommGroup V] [Module ℝ V] (i : S) (z : Rn d)
    (D Q : Rn d → V) : V :=
  ∑ a, ∑ b,
    ((B.g i z a b / 2) • (Q (unitVec a + unitVec b) - Q (unitVec a) - Q (unitVec b)) +
      ((B.rho i z)⁻¹ * fderiv ℝ (B.coefficient i a b) z (unitVec a)) • D (unitVec b))

lemma trace_center {V : Type*} [AddCommGroup V] [Module ℝ V] (i : S)
    (D Q : Rn d → V) : traceAt B i (B.c i i) D Q = tension B i D Q := rfl

private lemma sym_sum {ι : Type*} [Fintype ι] (F G : ι → ι → ℝ)
    (h : ∀ a b, F a b + F b a = G a b + G b a) :
    (∑ a, ∑ b, F a b) = ∑ a, ∑ b, G a b := by
  have he : (∑ a, ∑ b, (F a b + F b a)) = ∑ a, ∑ b, (G a b + G b a) := by
    simp only [h]
  simp only [Finset.sum_add_distrib] at he
  have hc (K : ι → ι → ℝ) : (∑ a, ∑ b, K b a) = ∑ a, ∑ b, K a b := Finset.sum_comm
  rw [hc F,hc G] at he
  linarith

private lemma div_algebra {ι : Type*} [Fintype ι]
    (r c : ℝ) (hr : r ≠ 0) (g h J : ι → ι → ℝ) (u k : ι → ℝ)
    (hs : ∀ a b, g a b = g b a) :
    r⁻¹ * (∑ a, ∑ b, (h a b * (c * u b) + r * g a b * (k a * u b + c * J a b))) =
      (∑ a, ∑ b, g a b * ((2:ℝ)⁻¹ * (k a * u b + k b * u a))) +
      c * (∑ a, ∑ b, ((g a b / 2) * (J a b + J b a) +
        (r⁻¹ * h a b) * u b)) := by
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply sym_sum
  intro a b
  rw [hs a b]
  field_simp
  ring

omit [T2Space G] [ConnectedSpace G] [FiniteDimensional ℂ E] in
lemma flux_smooth (I : Induced A Ω R) {i : S} {z : Rn d} (hz : z ∈ (B.c i).target)
    {q : Rn d → G ⧸ A.stabilizer Ω} (hq : P.PlotAt q z)
    {χ : Rn d → ℝ} (hχ : ContDiffAt ℝ ∞ χ z) (Z : E) (a : Fin d) :
    ContDiffAt ℝ ∞ (flux B R I.m q Z χ i a) z :=
  cdSum (fun b => ((B.rho_smooth i z hz).mul (B.smooth i z hz a b)).mul
    (hχ.mul (current_smooth I hq Z (unitVec b))))

/-- Local first variation against an arbitrary cutoff times an infinitesimal
isometry. The divergence includes the Riemannian density ρ. -/
theorem first_variation (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    (L : P.Exponential) {i : S} {z : Rn d} (hz : z ∈ (B.c i).target)
    {q : Rn d → G ⧸ A.stabilizer Ω} (hq : ∀ᶠ y in 𝓝 z, P.PlotAt q y)
    {χ : Rn d → ℝ} (hχ : ContDiffAt ℝ ∞ χ z) (Z : E)
    {Q : Rn d → P.lie (A.stabilizer Ω)}
    (hQ : ∀ v, OrbitAcceleration R I.m (fun t : ℝ => q (z+t • v)) (Q v)) :
    HasDerivAt (fun t => energy B R I.m i (deform L Z χ q t) z)
      (B.divAt (flux B R I.m q Z χ) i z -
        χ z * I.m (q z) (traceAt B i z (speed R q z) Q) (fundamental R Z (q z))) 0 := by
  let J := fun a b => fderiv ℝ (current R I.m q Z (unitVec b)) z (unitVec a)
  let u := fun b => current R I.m q Z (unitVec b) z
  let k := fun a => fderiv ℝ χ z (unitVec a)
  let D := fun a b => fderiv ℝ (B.coefficient i a b) z (unitVec a)
  have hc (a b : Fin d) : ContDiffAt ℝ ∞ (B.coefficient i a b) z :=
    (B.rho_smooth i z hz).mul (B.smooth i z hz a b)
  have hu (b : Fin d) := current_smooth I hq.self_of_nhds Z (unitVec b)
  have df (a : Fin d) : fderiv ℝ (flux B R I.m q Z χ i a) z (unitVec a) =
      ∑ b, (D a b * (χ z * u b) + B.rho i z * B.g i z a b * (k a * u b + χ z * J a b)) := by
    unfold flux
    rw [dirSum (f := fun b y => B.coefficient i a b y *
      (χ y * current R I.m q Z (unitVec b) y)) (fun b => (hc a b).mul (hχ.mul (hu b)))]
    apply Finset.sum_congr rfl
    intro b _
    rw [dirMul ((hc a b).differentiableAt (by simp)) ((hχ.mul (hu b)).differentiableAt (by simp)),
        dirMul (hχ.differentiableAt (by simp)) ((hu b).differentiableAt (by simp))]
    rfl
  let W := fundamental R Z (q z)
  have htrace : I.m (q z) (traceAt B i z (speed R q z) Q) W =
      ∑ a, ∑ b, ((B.g i z a b / 2) * (J a b + J b a) +
        ((B.rho i z)⁻¹ * D a b) * u b) := by
    simp only [traceAt,map_sum,LinearMap.sum_apply,map_add,LinearMap.add_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [show J a b + J b a = I.m (q z) (Q (unitVec a + unitVec b) - Q (unitVec a) -
      Q (unitVec b)) W from current_cross h M I hq Z (unitVec a) (unitVec b) hQ]
    rfl
  have he : B.divAt (flux B R I.m q Z χ) i z =
      (∑ a, ∑ b, B.g i z a b * ((2:ℝ)⁻¹ * (k a * u b + k b * u a))) +
      χ z * I.m (q z) (traceAt B i z (speed R q z) Q) W := by
    unfold MetricAtlas.divAt
    change (B.rho i z)⁻¹ * (∑ a, fderiv ℝ (flux B R I.m q Z χ i a) z (unitVec a)) = _
    simp only [df,htrace]
    exact div_algebra _ _ (B.rho_pos i z hz).ne' _ D J u k (B.symm i z hz)
  rw [he,add_sub_cancel_right]
  exact energy_deriv B I L Z hq.self_of_nhds (hχ.differentiableAt (by simp)) i

theorem div_current (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {i : S} {z : Rn d} (hz : z ∈ (B.c i).target)
    {q : Rn d → G ⧸ A.stabilizer Ω} (hq : ∀ᶠ y in 𝓝 z, P.PlotAt q y)
    (Z : E) {Q : Rn d → P.lie (A.stabilizer Ω)}
    (hQ : ∀ v, OrbitAcceleration R I.m (fun t : ℝ => q (z+t • v)) (Q v)) :
    B.divAt (flux B R I.m q Z (fun _ => 1)) i z =
      I.m (q z) (traceAt B i z (speed R q z) Q) (fundamental R Z (q z)) := by
  obtain ⟨L⟩ := exponential_nonempty P
  have hh := first_variation B h M I L hz hq (χ := fun _ => 1) contDiffAt_const Z hQ
  have hd := energy_deriv B I L Z hq.self_of_nhds (χ := fun _ => 1) (differentiableAt_const _) i
  have he := hh.unique hd
  simpa [sub_eq_zero] using he

theorem div_zero_iff (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {i : S} {z : Rn d} (hz : z ∈ (B.c i).target)
    {q : Rn d → G ⧸ A.stabilizer Ω} (hq : ∀ᶠ y in 𝓝 z, P.PlotAt q y)
    {Q : Rn d → P.lie (A.stabilizer Ω)}
    (hQ : ∀ v, OrbitAcceleration R I.m (fun t : ℝ => q (z+t • v)) (Q v)) :
    (∀ Z : E, B.divAt (flux B R I.m q Z (fun _ => 1)) i z = 0) ↔
      traceAt B i z (speed R q z) Q = 0 := by
  let b := traceAt B i z (speed R q z) Q
  simp only [fun Z => div_current B h M I hz hq Z hQ]
  constructor
  · intro h0
    by_contra hn
    obtain ⟨X,hX⟩ := dProject_surjective R (rep (q z)) b
    have he := h0 (P.ad (rep (q z)) X)
    rw [fundamental,← P.ad_mul,inv_mul_cancel,P.ad_one,hX] at he
    exact (I.positive (q z) b hn).ne' he
  · intro he Z
    rw [he]
    simp

end KillingVariation
end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit KillingAtOrigin
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

open FrameComparison
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

namespace KillingVariation
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : ℕ} (B : MetricAtlas d μ)
  (R : P.RealForm K) (m : MetricTensor P K)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]


/-- A single one-parameter subgroup is smooth. This uses only the group
law along the fixed generator and the differentiability at time zero. -/
lemma exp_smooth_line (L : P.Exponential) (X : E) :
    ContDiffAt ℝ ∞ (fun t : ℝ => P.e (L.exp (t • X))) 0 := by
  let x := fun t : ℝ => P.e (L.exp (t • X))
  let m := fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)
  let D := fun t : ℝ => fderiv ℝ m (x t,0) (0,X)
  have h0 : x 0 = 0 := ((congrArg P.e (L.tangent X).start).trans P.centre)
  have hx : HasDerivAt x X 0 := (L.tangent X).speed
  have hm : ContDiffAt ℝ ∞ m (0,0) := prod_smooth P
  have hp : DifferentiableAt ℝ (fun t => (x t,(0:E))) 0 :=
    hx.differentiableAt.prodMk (differentiableAt_const _)
  have hj : ContDiffAt ℝ ∞ (fderiv ℝ m) (x 0,0) := by
    rw [h0]
    exact hm.fderiv_right (by simp)
  have ht : Tendsto (fun t => (x t,(0:E))) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [ContinuousAt,h0] using hp.continuousAt
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt x (D s) s := by
    filter_upwards [ht.eventually (near_diff hm), (L.tangent X).inverse_chart] with s hs hi
    have hs' : DifferentiableAt ℝ m (x s,x 0) := by rw [h0];exact hs
    have hd : HasDerivAt (fun t => x (s+t)) (D s) 0 := by
      have hd' := hs'.hasFDerivAt.comp_hasDerivAt 0 (pair_speed (hasDerivAt_const (0:ℝ) (x s)) hx)
      rw [h0] at hd'
      refine hd'.congr_of_eventuallyEq ?_
      filter_upwards [(L.tangent X).inverse_chart] with t hi'
      simp only [m,Function.comp_apply,x,L.add_time,hi,hi']
    have hds : HasDerivAt (fun t => x (s+t)) (D s) (s-s) := by rw [sub_self];exact hd
    let τ : ℝ → ℝ := fun t => t-s
    have hiτ : HasDerivAt τ 1 s := (hasDerivAt_id' s).sub_const s
    have heτ : HasDerivAt (fun t => x (s+t)) (D s) (τ s) := hds
    have heq (r : ℝ) : s + (r-s) = r := by abel
    simpa only [Function.comp_def,τ,heq,one_smul] using heτ.scomp s hiτ
  apply contDiffAt_infty.mpr
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    exact ⟨{s | HasDerivAt x (D s) s},hd,fun s hs =>
      (show HasDerivAt x (D s) s from hs).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ]
    apply contDiffAt_succ_iff_hasFDerivAt.mpr
    refine ⟨fun t => ContinuousLinearMap.toSpanSingleton ℝ (D t),
      ⟨{s | HasDerivAt x (D s) s},hd,fun s hs => hs⟩, ?_⟩
    have hu : ContDiffAt ℝ n (fun t => (x t,(0:E))) 0 := ih.prodMk contDiffAt_const
    have hv : ContDiffAt ℝ n D 0 :=
      ((contDiffAt_infty.mp hj n).comp (f := fun t => (x t,(0:E))) 0 hu).clm_apply contDiffAt_const
    exact (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight hv

omit [IsScalarTower ℝ ℂ E] in
lemma smooth_lift_mul (s : D → G) (c : D → G) {x : D}
    (hs : P.SmoothLiftAt s x) (hc : P.SmoothLiftAt c x) :
    P.SmoothLiftAt (fun y => c y * s y) x := by
  refine ⟨hc.1.mul hs.1,?_⟩
  let g := (s x)⁻¹
  let u := fun y => (c x)⁻¹ * c y
  let v := fun y => (s x)⁻¹ * s y
  let w := fun y => g * u y * g⁻¹
  have hu : ContinuousAt u x := continuousAt_const.mul hc.1
  have hv : ContinuousAt v x := continuousAt_const.mul hs.1
  have hw : ContinuousAt w x := (continuousAt_const.mul hu).mul continuousAt_const
  have hu₀ : u x = 1 := inv_mul_cancel _
  have hv₀ : v x = 1 := inv_mul_cancel _
  have hw₀ : w x = 1 := by simp [w,hu₀]
  have hu' : ContDiffAt ℝ ∞ (fun y => P.e (u y)) x := hc.2
  have hv' : ContDiffAt ℝ ∞ (fun y => P.e (v y)) x := hs.2
  have hm : ContDiffAt ℝ ∞ (fun z => P.e (g * P.e.symm z * g⁻¹)) (P.e (u x)) := by
    rw [hu₀,P.centre]
    exact (P.conjugation g).restrict_scalars ℝ
  have hw' : ContDiffAt ℝ ∞ (fun y => P.e (w y)) x := by
    refine (hm.comp x hu').congr_of_eventuallyEq ?_
    have h0 : u x ∈ P.e.source := hu₀.symm ▸ P.one_mem
    filter_upwards [hu (P.e.open_source.mem_nhds h0)] with y hy
    simp only [Function.comp_apply,P.e.left_inv hy,w]
  have hprod : ContDiffAt ℝ ∞ (fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2))
      (P.e (w x),P.e (v x)) := by
    rw [hw₀,hv₀,P.centre]
    exact prod_smooth P
  refine (hprod.comp x (hw'.prodMk hv')).congr_of_eventuallyEq ?_
  have h0 : v x ∈ P.e.source := hv₀.symm ▸ P.one_mem
  have h1 : w x ∈ P.e.source := hw₀.symm ▸ P.one_mem
  filter_upwards [hv (P.e.open_source.mem_nhds h0),hw (P.e.open_source.mem_nhds h1)] with y hy hy'
  rw [Function.comp_apply,P.e.left_inv hy',P.e.left_inv hy]
  dsimp only [w,v,g,u]
  group

lemma exp_lift (L : P.Exponential) (Z : E) {ψ : D → ℝ} {x : D}
    (hψ : ContDiffAt ℝ ∞ ψ x) :
    P.SmoothLiftAt (fun y => L.exp (ψ y • Z)) x := by
  let u := fun y => ψ y - ψ x
  have hu : ContDiffAt ℝ ∞ u x := hψ.sub contDiffAt_const
  have h0 : u x = 0 := sub_self _
  have he (y : D) : L.exp (ψ y • Z) =
      L.exp (ψ x • Z) * L.exp (u y • Z) := by
    rw [← L.add_time,show ψ x + u y = ψ y by dsimp only [u];abel]
  have hv : ContinuousAt (fun t : ℝ => L.exp (t • Z)) (u x) := by
    rw [h0]
    exact (L.tangent Z).cont
  have hd : ContDiffAt ℝ ∞ (fun t : ℝ => P.e (L.exp (t • Z))) (u x) := by
    rw [h0]
    exact exp_smooth_line L Z
  constructor
  · apply (continuousAt_const (y := L.exp (ψ x • Z)) |>.mul (hv.comp hu.continuousAt)).congr_of_eventuallyEq
    exact Eventually.of_forall he
  · apply (hd.comp x hu).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro y
    simp only [Function.comp_apply,he y,inv_mul_cancel_left]

/-- Smooth action of exp(ψ Z) on any smooth quotient plot. -/
lemma exp_plot (L : P.Exponential) (Z : E) {ψ : D → ℝ} {x : D} {q : D → G ⧸ K}
    (hψ : ContDiffAt ℝ ∞ ψ x) (hq : P.PlotAt q x) :
    P.PlotAt (fun y => left (L.exp (ψ y • Z)) (q y)) x := by
  obtain ⟨s,hs,he⟩ := hq
  refine ⟨fun y => L.exp (ψ y • Z) * s y, smooth_lift_mul _ _ hs (exp_lift L Z hψ),?_⟩
  filter_upwards [he] with y hy
  rw [hy,left_project]

omit [IsScalarTower ℝ ℂ E] [IsTopologicalGroup G] in
lemma plot_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r : V → D}
    {q : D → G ⧸ K} {x : V} (hq : P.PlotAt q (r x)) (hr : ContDiffAt ℝ ∞ r x) :
    P.PlotAt (q ∘ r) x := by
  obtain ⟨s,hs,he⟩ := hq
  exact ⟨s ∘ r,⟨hs.1.comp hr.continuousAt,hs.2.comp _ hr⟩,hr.continuousAt.eventually he⟩

theorem deform_plot (L : P.Exponential) (Z : E) {χ : D → ℝ} {q : D → G ⧸ K}
    (t : ℝ) {x : D} (hχ : ContDiffAt ℝ ∞ χ x) (hq : P.PlotAt q x) :
    P.PlotAt (fun p : ℝ × D => deform L Z χ q p.1 p.2) (t,x) :=
  exp_plot L Z (ψ := fun p => p.1 * χ p.2) (q := q ∘ Prod.snd)
    (contDiffAt_fst.mul (hχ.comp _ contDiffAt_snd)) (plot_comp hq contDiffAt_snd)

end KillingVariation
end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit KillingAtOrigin
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

open FrameComparison
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

namespace KillingVariation
variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {Ω : Forms n Y} {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : ℕ} (B : MetricAtlas d μ)
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]


variable {B : MetricAtlas d μ}
    {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]

/-- The Euler equation can equivalently be tested by divergence of the
Killing currents in the distinguished lift of each source chart. -/
theorem intrinsic_divergence_iff (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {C : SheetCover B Γ U} {f : U → G ⧸ A.stabilizer Ω} (hf : SmoothReduction C P f) :
    IntrinsicEquation C R I.m f ↔
      ∀ (x : U) (Z : E), B.divAt (flux B R I.m
        (fun y => f (C.turn x • C.lift (C.proj x) y)) Z (fun _ => 1))
          (C.proj x) (B.c (C.proj x) (C.proj x)) = 0 := by
  apply forall_congr'
  intro x
  let i := C.proj x
  let z := B.c i i
  let q := fun y => f (C.turn x • C.lift i y)
  have hz : z ∈ (B.c i).target := (B.c i).map_source (B.center i)
  have hq : ∀ᶠ y in 𝓝 z, P.PlotAt q y := by
    filter_upwards [(B.c i).open_target.mem_nhds hz] with y hy
    exact hf i (C.turn x) y hy
  have he (v : Rn d) : QuotientVelocity R (f ∘ ray C x v) (speed R q z v) :=
    speed_spec R hq.self_of_nhds v
  constructor
  · rintro ⟨D,Q,hD,hQ,hT⟩
    have hD' : speed R q z = D := funext fun v => velocity_unique I (he v) (hD v)
    apply (div_zero_iff B h M I hz hq (Q := Q) hQ).mpr
    exact hD'.symm ▸ hT
  · intro ht
    choose Q hQ using (fun v => existence h I (directions hf x v))
    exact ⟨speed R q z,Q,he,hQ,(div_zero_iff B h M I hz hq (Q := Q) hQ).mp ht⟩

theorem mabuchi_divergence_iff (h : Kahler Ω) (M : MomentMap A Ω) (I : Induced A Ω R)
    {C : SheetCover B Γ U} {f : U → G ⧸ A.stabilizer Ω} (hf : SmoothReduction C P f) :
    MabuchiEquation C (formOrbit A Ω ∘ f) ↔
      ∀ (x : U) (Z : E), B.divAt (flux B R I.m
        (fun y => f (C.turn x • C.lift (C.proj x) y)) Z (fun _ => 1))
          (C.proj x) (B.c (C.proj x) (C.proj x)) = 0 :=
  (equation_iff h M I hf).symm.trans (intrinsic_divergence_iff h M I hf)

end KillingVariation
end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit KillingAtOrigin
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

open FrameComparison
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)

namespace KillingVariation
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : ℕ} (B : MetricAtlas d μ)

/-- Coordinate vector density dual to the Killing current. -/
def J (R : P.RealForm K) (m : MetricTensor P K) (i : S)
    (q : Rn d → G ⧸ K) (Z : E) (a : Fin d) (z : Rn d) : ℝ :=
  ∑ b, B.coefficient i a b z * current R m q Z (unitVec b) z

variable [FiniteDimensional ℝ E]
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {Ω : Forms n Y} {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}

lemma J_smooth (I : Induced A Ω R) {i : S} {z : Rn d} (hz : z ∈ (B.c i).target)
    {q : Rn d → G ⧸ A.stabilizer Ω} (hq : P.PlotAt q z) (Z : E) (a : Fin d) :
    ContDiffAt ℝ ∞ (J B R I.m i q Z a) z :=
  cdSum (fun b => ((B.rho_smooth i z hz).mul (B.smooth i z hz a b)).mul
    (current_smooth I hq Z (unitVec b)))

private lemma polynomial_contraction (g p : Fin d → Fin d → ℝ)
    (hg : ∀ a b, g a b = g b a) (u v : Fin d → ℝ) (N t : ℝ) :
    (∑ a, ∑ b, g a b * ((2:ℝ)⁻¹ * (p a b +
      t * (u a * v b + u b * v a) + t ^ 2 * (u a * u b * N)))) -
    (∑ a, ∑ b, g a b * ((2:ℝ)⁻¹ * p a b)) =
    t * (∑ a, ∑ b, g a b * (u a * v b)) +
    t ^ 2 * (∑ a, ∑ b, g a b * ((2:ℝ)⁻¹ * (u a * u b * N))) := by
  have he : (∑ a, ∑ b, g a b * (u b * v a)) = ∑ a, ∑ b, g a b * (u a * v b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hg a b]
  calc
    _ = t * (2:ℝ)⁻¹ * (∑ a, ∑ b, g a b * (u a * v b)) +
        t * (2:ℝ)⁻¹ * (∑ a, ∑ b, g a b * (u b * v a)) +
        t ^ 2 * (∑ a, ∑ b, g a b * ((2:ℝ)⁻¹ * (u a * u b * N))) := by
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by rw [he]; ring

/-- Along a localized isometry, the energy difference is *exactly*
quadratic. Its linear coefficient with density is the test of the current. -/
theorem energy_polynomial (I : Induced A Ω R) (L : P.Exponential) (Z : E)
    {i : S} {q : Rn d → G ⧸ A.stabilizer Ω}
    (hq : ∀ z ∈ (B.c i).target, P.PlotAt q z)
    {χ : Rn d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {K : Set (Rn d)} (hK : IsCompact K) (hsub : Function.support χ ⊆ K) :
    ∃ D H : Rn d → ℝ, ContinuousOn D (B.c i).target ∧ ContinuousOn H (B.c i).target ∧
      (∀ z ∈ (B.c i).target, z ∉ K → D z = 0 ∧ H z = 0) ∧
      (∀ t z, z ∈ (B.c i).target →
        energy B R I.m i (deform L Z χ q t) z - energy B R I.m i q z =
          t * D z + t ^ 2 * H z) ∧
      ∀ z ∈ (B.c i).target, B.rho i z * D z =
        ∑ a, fderiv ℝ χ z (axis a) * J B R I.m i q Z a z := by
  let u := fun z (a : Fin d) => fderiv ℝ χ z (unitVec a)
  let v := fun z (a : Fin d) => current R I.m q Z (unitVec a) z
  let N := fun z => I.m (q z) (fundamental R Z (q z)) (fundamental R Z (q z))
  let D := fun z => ∑ a, ∑ b, B.g i z a b * (u z a * v z b)
  let H := fun z => ∑ a, ∑ b, B.g i z a b * ((2:ℝ)⁻¹ * (u z a * u z b * N z))
  have hu (z : Rn d) (a : Fin d) : ContDiffAt ℝ ∞ (fun y => u y a) z :=
    dirSmooth hχ.contDiffAt (unitVec a)
  refine ⟨D,H,?_,?_,?_,?_,?_⟩
  · intro z hz
    have hd : ContDiffAt ℝ ∞ D z :=
      cdSum fun a => cdSum fun b => (B.smooth i z hz a b).mul
        ((hu z a).mul (current_smooth I (hq z hz) Z (unitVec b)))
    exact hd.continuousAt.continuousWithinAt
  · intro z hz
    have hh : ContDiffAt ℝ ∞ H z :=
      cdSum fun a => cdSum fun b => (B.smooth i z hz a b).mul
        (contDiffAt_const.mul (((hu z a).mul (hu z b)).mul (killing_norm_smooth I (hq z hz) Z)))
    exact hh.continuousAt.continuousWithinAt
  · intro z _ hz
    have hOff : Off K χ := by
      intro x hx
      by_contra hn
      exact hx (hsub hn)
    have he (a : Fin d) : u z a = 0 := zeroDir (offGerm hK hOff hz) (unitVec a)
    simp [D,H,he]
  · intro t z hz
    have hd : DifferentiableAt ℝ χ z := hχ.contDiffAt.differentiableAt (by simp)
    simp only [energy,gram_formula I L Z (hq z hz) hd]
    exact polynomial_contraction (B.g i z)
      (fun a b => gram R I.m q z (unitVec a) (unitVec b))
      (B.symm i z hz) (u z) (v z) (N z) t
  · intro z _
    simp only [D,J,MetricAtlas.coefficient,Finset.mul_sum,ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet.axis,u,v,unitVec]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end KillingVariation
end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit KillingAtOrigin
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn RealBil)

namespace KillingVariation
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {Ω : Forms n Y} {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : ℕ} {B : MetricAtlas d μ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]

lemma speed_congr (R : P.RealForm K) {q r : D → G ⧸ K}
    {x : D} (he : q =ᶠ[𝓝 x] r) (v : D) : speed R q x v = speed R r x v := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa only [zero_smul, add_zero] using hc.tendsto
  have h : (fun t : ℝ => q (x + t • v)) =ᶠ[𝓝 0] fun t => r (x + t • v) := ht.eventually he
  unfold speed
  apply congrArg
  funext V
  apply propext
  constructor
  · rintro ⟨a,c,X,hc,he',hv⟩
    exact ⟨a,c,X,hc,h.symm.trans he',hv⟩
  · rintro ⟨a,c,X,hc,he',hv⟩
    exact ⟨a,c,X,hc,h.trans he',hv⟩

lemma energy_congr (B : MetricAtlas d μ) (R : P.RealForm K) (m : MetricTensor P K)
    (i : S) {q r : Rn d → G ⧸ K} {z : Rn d} (he : q =ᶠ[𝓝 z] r) :
    energy B R m i q z = energy B R m i r z := by
  simp only [energy,gram,speed_congr R he,he.eq_of_nhds]

/-- A local smooth lift differentiates to a single linear map, independent
of how one approaches the base point in the parameter domain. -/
lemma linear_speed (R : P.RealForm K) {q : D → G ⧸ K} {z : D} (hq : P.PlotAt q z) :
    ∃ M : D →ₗ[ℝ] P.lie K, ∀ γ : ℝ → D, γ 0 = z → ∀ v, HasDerivAt γ v 0 →
      QuotientVelocity R (q ∘ γ) (M v) := by
  obtain ⟨s,hs,he⟩ := hq
  let x := fun w => P.e ((s z)⁻¹ * s w)
  have hd : DifferentiableAt ℝ x z := hs.2.differentiableAt (by simp)
  refine ⟨(dProject R (s z)).comp (fderiv ℝ x z).toLinearMap,?_⟩
  intro γ hγ v hv
  have hg : Tendsto γ (𝓝 0) (𝓝 z) := hγ ▸ hv.continuousAt.tendsto
  refine ⟨s z,s ∘ γ,fderiv ℝ x z v,⟨?_,?_,?_⟩,hg.eventually he,rfl⟩
  · rw [Function.comp_apply,hγ,inv_mul_cancel]
  · exact continuousAt_const.mul ((show ContinuousAt s (γ 0) by rw [hγ];exact hs.1).comp hv.continuousAt)
  · have h := (show DifferentiableAt ℝ x (γ 0) by rwa [hγ]).hasFDerivAt.comp_hasDerivAt 0 hv
    rw [hγ] at h
    exact h

lemma gram_transport (I : Induced A Ω R) {q r : D → G ⧸ A.stabilizer Ω}
    {x y : D} (hq : P.PlotAt q y) (T : D → D) (hT : DifferentiableAt ℝ T x)
    (hxy : T x = y) (g : G) (he : r =ᶠ[𝓝 x] fun z => left g (q (T z))) :
    ∃ H : D →ₗ[ℝ] D →ₗ[ℝ] ℝ, (∀ v w, gram R I.m q y v w = H v w) ∧
      ∀ v w, gram R I.m r x v w = H (fderiv ℝ T x v) (fderiv ℝ T x w) := by
  obtain ⟨M,hM⟩ := linear_speed R hq
  refine ⟨(I.m (q y)).compl₁₂ M M,?_,?_⟩
  · have hs (v : D) : speed R q y v = M v :=
      speed_eq I (hM _ (by simp only [zero_smul,add_zero])
        v (by simpa using dirHas (differentiableAt_id (𝕜 := ℝ) (x := y)) v))
    intro v w
    rw [gram,hs,hs]
    rfl
  · have hs (v : D) : speed R r x v = dLeft R g (q y) (M (fderiv ℝ T x v)) := by
      rw [speed_congr R he]
      let γ := fun t : ℝ => T (x+t • v)
      have hg : γ 0 = y := by simp only [γ,zero_smul,add_zero,hxy]
      have hl := velocity_left (hM γ hg _ (dirHas hT v)) g
      rw [Function.comp_apply,hg] at hl
      exact speed_eq I hl
    have hr : r x = left g (q y) := he.eq_of_nhds.trans (by rw [hxy])
    intro v w
    rw [gram,hs,hs,hr,I.invariant]
    rfl

/-- Energy computed on any sheet equals the density in the distinguished
chart centred at the underlying source point. Only the chosen sheet needs
a smooth lift at that point. -/
theorem energy_on_chart (B : MetricAtlas d μ) (C : SheetCover B Γ U) (ρ : Γ →* G)
    (I : Induced A Ω R) {f : U → G ⧸ A.stabilizer Ω}
    (hf : ∀ (a : Γ) x, f (a • x) = left (ρ a) (f x))
    (i : S) (a : Γ) (s : S) (hs : s ∈ (B.c i).source)
    (hq : P.PlotAt (fun z => f (a • C.lift i z)) (B.c i s)) :
    energy B R I.m i (fun z => f (a • C.lift i z)) (B.c i s) =
      energy B R I.m s (fun z => f ((1:Γ) • C.lift s z)) (B.c s s) := by
  let x := B.c s s
  let y := B.c i s
  let q := fun z => f (a • C.lift i z)
  let r := fun z => f ((1:Γ) • C.lift s z)
  let T := B.tr s i
  have hc := B.center s
  have ht : T x = y := by
    change B.c i ((B.c s).symm (B.c s s)) = _
    rw [(B.c s).left_inv hc]
  have hT : ContDiffAt ℝ ∞ T x :=
    B.change s i x ((B.c s).map_source hc) (by rw [(B.c s).left_inv hc];exact hs)
  obtain ⟨b,hb⟩ := C.change_lift s i s hc hs
  have he : r =ᶠ[𝓝 x] fun z => left (ρ (b*a⁻¹)) (q (T z)) := by
    filter_upwards [hb] with z hz
    simp only [r,q,one_smul,hz,← hf,mul_smul,inv_smul_smul,T]
  obtain ⟨H,hH,hH'⟩ := gram_transport I (q := q) (r := r) (y := y) (x := x) hq T
    (hT.differentiableAt (by simp)) ht _ he
  let H' : RealBil (Rn d) := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp H)
  change energy B R I.m i q y = energy B R I.m s r x
  unfold energy
  simp only [hH,hH',mul_left_comm (B.g i y _ _) ((2 : ℝ)⁻¹),
    mul_left_comm (B.g s x _ _) ((2 : ℝ)⁻¹),← Finset.mul_sum]
  exact congrArg (fun z : ℝ => (2 : ℝ)⁻¹ * z) (B.traceChange s i s hc hs H').symm

end KillingVariation
end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit KillingAtOrigin
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn RealBil)

namespace KillingVariation
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y]
    {Ω : Forms n Y} {A : HolAction P n Y} {R : P.RealForm (A.stabilizer Ω)}
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {d : ℕ} {B : MetricAtlas d μ}
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Γ : Type*} [Group Γ] {U : Type*} [TopologicalSpace U] [MulAction Γ U]

lemma energy_of_branch (B : MetricAtlas d μ) (C : SheetCover B Γ U) (ρ : Γ →* G)
    (I : Induced A Ω R) {f : U → G ⧸ A.stabilizer Ω}
    (hf : ∀ (a : Γ) x, f (a • x) = left (ρ a) (f x))
    (i : S) (a : Γ) {z : Rn d} (hz : z ∈ (B.c i).target)
    {q : Rn d → G ⧸ A.stabilizer Ω}
    (he : ∀ y, y ∈ (B.c i).target → f (a • C.lift i y) = q y)
    (hq : P.PlotAt q z) :
    let s := (B.c i).symm z
    energy B R I.m s (fun w => f ((1:Γ) • C.lift s w)) (B.c s s) =
      energy B R I.m i q z := by
  let s := (B.c i).symm z
  have hc : B.c i s = z := (B.c i).right_inv hz
  have hg : (fun w => f (a • C.lift i w)) =ᶠ[𝓝 z] q :=
    by
      filter_upwards [(B.c i).open_target.mem_nhds hz] with y hy
      exact he y hy
  have hp : P.PlotAt (fun w => f (a • C.lift i w)) (B.c i s) := by
    obtain ⟨l,hl,hq'⟩ := hq
    rw [hc]
    exact ⟨l,hl,hg.trans hq'⟩
  have ht := energy_on_chart B C ρ I hf i a s ((B.c i).map_target hz) hp
  rw [hc] at ht
  exact ht.symm.trans (energy_congr _ _ _ _ hg)

lemma energy_off_support (B : MetricAtlas d μ) (C : SheetCover B Γ U)
    (R : P.RealForm K) (m : MetricTensor P K)
    {f g : U → G ⧸ K} {X : Set S} (hX : IsClosed X)
    (h : ∀ y, C.proj y ∉ X → f y = g y) {s : S} (hs : s ∉ X) :
    energy B R m s (fun z => f ((1:Γ) • C.lift s z)) (B.c s s) =
      energy B R m s (fun z => g ((1:Γ) • C.lift s z)) (B.c s s) := by
  apply energy_congr
  have hi := (B.c s).map_source (B.center s)
  have ht := ((B.c s).symm.continuousAt hi).tendsto
  rw [(B.c s).left_inv (B.center s)] at ht
  filter_upwards [(B.c s).open_target.mem_nhds hi,
    ht.eventually (hX.isOpen_compl.mem_nhds hs)] with z hz hz'
  apply h
  rw [C.deck,C.inverse s z hz]
  exact hz'

end KillingVariation
end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.ImmersionSecondFormNormality (Rn)
open ComplexFiberBundle.Analysis.HarmonicMaps.Dirichlet
namespace ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
open Orbit Orbit.LieChart InducedOrbit FrameComparison KillingAtOrigin

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
    {d : ℕ} {B : MetricAtlas d μ} {Γ : Type*} [Group Γ]
    {U : Type*} [TopologicalSpace U] [MulAction Γ U]
    (C : SheetCover B Γ U) (R : P.RealForm K) (m : MetricTensor P K)

def sourceHalf (F : ℝ → U → G ⧸ K) (t : ℝ) (s : S) : ℝ :=
  KillingVariation.energy B R m s (fun z => F t ((1:Γ) • C.lift s z)) (B.c s s)

def metricPull : PlotMetric d (G ⧸ K) :=
  fun q v w x => KillingVariation.gram R m q x v w

lemma center_turn (s : S) : C.turn (C.lift s (B.c s s)) = 1 := by
  let x := C.lift s (B.c s s)
  have hx : C.proj x = s := (C.inverse s _ ((B.c s).map_source (B.center s))).trans
    ((B.c s).left_inv (B.center s))
  apply (C.sheets (C.proj x) x (B.center _)).unique (C.turn_spec x)
  rw [hx,one_smul]

/-- On horizontal lines the branch in space-time restricts exactly
to the fixed-time chart. The speed computations use identical curves,
even before any differentiability assumption is made. -/
theorem sourceHalf_eq (F : ℝ → U → G ⧸ K) (t : ℝ) (s : S) :
    sourceHalf C R m F t s = Equivariant.energyDensity C (metricPull R m) F t s := by
  simp only [sourceHalf,Equivariant.energyDensity,center_turn,
    MetricAtlas.metricEnergy,metricPull,KillingVariation.energy,
    KillingVariation.gram,KillingVariation.speed,SheetCover.branch,
    map_add,map_smul,tm_hor,spatial_hor,tm_point,spatial_point,smul_zero,add_zero]
  rfl

end ComplexFiberBundle.Geometry.Mabuchi.GeodesicTrace
end
