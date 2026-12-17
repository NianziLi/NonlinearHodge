import ComplexFiberBundle.Geometry.Mabuchi.OrbitHolomorphicLimits
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import ComplexFiberBundle.Geometry.Mabuchi.HamiltonianImaginaryFlowGeodesic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section
open Filter Set MeasureTheory
open scoped Topology Manifold ContDiff
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
namespace ComplexFiberBundle.Geometry.Mabuchi.OrbitCharts
open Orbit Orbit.LieChart InducedOrbit
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

/-! Local submanifold charts for Proposition 5.27.
Project derivative probes onto the imaginary summand. A product of
stabilizer curves supplies the missing directions in the inverse
function theorem. This only uses the given exponential on individual
lines, and never assumes smooth dependence on its generator.
-/

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {P : LieChart G E} {K : Subgroup G}

omit [IsTopologicalGroup G] in
private lemma product_smooth (P : LieChart G E) :
    ContDiffAt ℝ ∞ (fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)) (0,0) :=
  P.product.restrict_scalars ℝ

private lemma strict_exp (L : P.Exponential) (X : E) :
    HasStrictDerivAt (fun t : ℝ => P.e (L.exp (t • X))) X 0 := by
  let f := fun t : ℝ => P.e (L.exp (t • X))
  let m := fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)
  let D := fun s => fderiv ℝ m (f s,0) (0,X)
  have h0 : f 0 = 0 := (congrArg P.e (L.tangent X).start).trans P.centre
  have h : HasDerivAt f X 0 := (L.tangent X).speed
  have hs : ContDiffAt ℝ ∞ m (0,0) := product_smooth P
  have hm : ContDiffAt ℝ 1 m (0,0) := hs.of_le (by simp)
  have hp : Tendsto (fun s => (f s,(0:E))) (𝓝 0) (𝓝 (0,0)) := by
    simpa only [ContinuousAt,h0] using
      (show ContinuousAt (fun s => (f s,(0:E))) 0 from
        h.continuousAt.prodMk continuousAt_const)
  have hD : ContinuousAt D 0 := by
    have hc : Tendsto (fun s => fderiv ℝ m (f s,0)) (𝓝 0) (𝓝 (fderiv ℝ m (0,0))) :=
      (hm.continuousAt_fderiv (by simp)).tendsto.comp hp
    have ht : ContinuousAt (fun s => fderiv ℝ m (f s,0)) 0 := by
      simpa only [ContinuousAt,h0] using hc
    exact ht.clm_apply continuousAt_const
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (D s) s := by
    filter_upwards [hp.eventually (hm.eventually (by simp)), (L.tangent X).inverse_chart]
      with s hs' hi
    have hms : DifferentiableAt ℝ m (f s,f 0) := by rw [h0]; exact hs'.differentiableAt_one
    have hr : HasDerivAt (fun t => f (s+t)) (D s) 0 := by
      have hd' := hms.hasFDerivAt.comp_hasDerivAt 0 (pair_speed (hasDerivAt_const 0 (f s)) h)
      rw [h0] at hd'
      refine hd'.congr_of_eventuallyEq ?_
      filter_upwards [(L.tangent X).inverse_chart] with t hi'
      simp only [m,Function.comp_apply,f,L.add_time,hi,hi']
    let τ : ℝ → ℝ := fun t => t-s
    have hτ : HasDerivAt τ 1 s := (hasDerivAt_id' s).sub_const s
    have hu : HasDerivAt (fun t => f (s+t)) (D s) (τ s) := by
      simpa only [τ,sub_self] using hr
    have heq (r : ℝ) : s + (r-s) = r := by abel
    simpa only [Function.comp_def,τ,heq,one_smul] using hu.scomp s hτ
  have hder := hasStrictDerivAt_of_hasDerivAt_of_continuousAt hd hD
  rwa [hd.self_of_nhds.unique h] at hder

private structure Regular (P : LieChart G E) (s : E → G) (d : E → E) : Prop where
  atZero : s 0 = 1
  cont : ContinuousAt s 0
  strict : ∃ D : E →L[ℝ] E, HasStrictFDerivAt (fun x => P.e (s x)) D 0
  rays : ∀ v : E, P.Curve (fun t : ℝ => s (t • v)) (d v)

private lemma Regular.mul {s r : E → G} {d b : E → E}
    (hs : Regular P s d) (hr : Regular P r b) :
    Regular P (fun x => s x * r x) (fun x => d x + b x) := by
  refine ⟨by rw [hs.atZero,hr.atZero,one_mul],hs.cont.mul hr.cont,?_,
    fun v => (hs.rays v).mul (hr.rays v)⟩
  obtain ⟨D,hD⟩ := hs.strict
  obtain ⟨B,hB⟩ := hr.strict
  let m := fun p : E × E => P.e (P.e.symm p.1 * P.e.symm p.2)
  have hm : ContDiffAt ℝ ∞ m (P.e (s 0),P.e (r 0)) := by
    rw [hs.atZero,hr.atZero,P.centre]
    exact product_smooth P
  have H := (hm.hasStrictFDerivAt_fderiv (by simp)).comp (0 : E) (hD.prodMk hB)
  refine ⟨_,H.congr_of_eventuallyEq ?_⟩
  have hs' : s 0 ∈ P.e.source := by rw [hs.atZero];exact P.one_mem
  have hr' : r 0 ∈ P.e.source := by rw [hr.atZero];exact P.one_mem
  filter_upwards [hs.cont (P.e.open_source.mem_nhds hs'),hr.cont (P.e.open_source.mem_nhds hr')]
    with x hx hy
  simp only [m,P.e.left_inv hx,P.e.left_inv hy]

private lemma Regular.of_line (P : LieChart G E) (D : E →L[ℝ] E) :
    Regular P (fun v => P.e.symm (D v)) D := by
  have h0 : D 0 ∈ P.e.target := by rw [map_zero];exact P.zero_mem
  refine ⟨by rw [map_zero,P.symm_zero],
    (P.e.continuousAt_symm h0).comp D.continuous.continuousAt,⟨D,?_⟩,?_⟩
  · apply D.hasStrictFDerivAt.congr_of_eventuallyEq
    filter_upwards [D.continuous.continuousAt (P.e.open_target.mem_nhds h0)] with x hx
    exact (P.e.right_inv hx).symm
  · intro v
    simpa only [map_smul] using P.line (D v)

private lemma Regular.of_exp (L : P.Exponential) (X : E) (f : E →L[ℝ] ℝ) :
    Regular P (fun v => L.exp (f v • X)) (fun v => f v • X) := by
  let c := fun t : ℝ => L.exp (t • X)
  have h0 : c (f 0) = 1 := by rw [map_zero];exact (L.tangent X).start
  have hc : ContinuousAt c (f 0) := by rw [map_zero];exact (L.tangent X).cont
  have he : HasStrictDerivAt (fun t => P.e (c t)) X (f 0) := by
    rw [map_zero]; exact strict_exp L X
  refine ⟨h0,hc.comp f.continuous.continuousAt,
    ⟨_,he.hasStrictFDerivAt.comp (0:E) f.hasStrictFDerivAt⟩,?_⟩
  intro v
  simpa only [map_smul,smul_eq_mul] using (L.tangent X).scale (f v)

variable [FiniteDimensional ℝ E]

private lemma Regular.open_at {s : E → G} (hs : Regular P s id) :
    Filter.map s (𝓝 0) = 𝓝 (1 : G) := by
  obtain ⟨D,hD⟩ := hs.strict
  have he : D = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
    apply ContinuousLinearMap.ext
    intro v
    have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have h0 : HasFDerivAt (fun x => P.e (s x)) D ((0:ℝ) • v) := by
      rw [zero_smul];exact hD.hasFDerivAt
    have hu : HasDerivAt (fun t : ℝ => P.e (s (t • v))) (D v) 0 :=
      h0.comp_hasDerivAt (l := fun x => P.e (s x)) (0:ℝ) hl
    exact hu.unique (hs.rays v).speed
  rw [he] at hD
  have hm := hD.map_nhds_eq_of_equiv
  rw [hs.atZero,P.centre] at hm
  have ht : Filter.map P.e.symm (𝓝 0) = 𝓝 (1 : G) := by
    simpa only [P.symm_zero] using P.e.symm.map_nhds_eq P.zero_mem
  rw [← ht]
  apply Eq.trans _ (congrArg (Filter.map P.e.symm) hm)
  rw [Filter.map_map]
  apply Filter.map_congr
  have hc : s 0 ∈ P.e.source := by rw [hs.atZero];exact P.one_mem
  filter_upwards [hs.cont (P.e.open_source.mem_nhds hc)] with x hx
  exact (P.e.left_inv hx).symm

private lemma stabilizer_component (L : P.Exponential)
    (hex : ∀ u : E, u ∈ P.lie K → ∀ t : ℝ, L.exp (t • u) ∈ K)
    (B : E →ₗ[ℝ] E) (hb : ∀ v, B v ∈ P.lie K) :
    ∃ s : E → G, Regular P s B ∧ ∀ v, s v ∈ K := by
  classical
  let b := Module.finBasis ℝ E
  let α := Fin (Module.finrank ℝ E)
  let φ : α → E →L[ℝ] ℝ := fun i => (b.coord i).toContinuousLinearMap
  let d (u : Finset α) (v : E) := ∑ i ∈ u, (φ i v) • B (b i)
  have make (u : Finset α) : ∃ s : E → G, Regular P s (d u) ∧ ∀ v, s v ∈ K := by
    induction u using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1,⟨rfl,continuousAt_const,⟨0,hasStrictFDerivAt_const _ _⟩,?_⟩,
        fun _ => K.one_mem⟩
      intro v
      simpa only [d,Finset.sum_empty] using P.constant_curve
    | @insert i u hi ih =>
      obtain ⟨s,hs,hk⟩ := ih
      have hline := Regular.of_exp L (B (b i)) (φ i)
      refine ⟨_,?_,fun v => K.mul_mem (hex _ (hb (b i)) (φ i v)) (hk v)⟩
      simpa only [d,Finset.sum_insert hi] using hline.mul hs
  have he : d Finset.univ = B := by
    funext v
    have hh := congrArg B (b.sum_repr v)
    rw [map_sum] at hh
    simp only [map_smul] at hh
    exact hh
  rw [← he]
  exact make Finset.univ

/-- The projection of every sufficiently small imaginary slice contains
a neighborhood of the chosen coset. -/
lemma slice_neighborhood (L : P.Exponential)
    (hex : ∀ u : E, u ∈ P.lie K → ∀ t : ℝ, L.exp (t • u) ∈ K)
    (R : P.RealForm K) (a : G) {V : Set (P.lie K)} (hV : V ∈ 𝓝 0) :
    ∀ᶠ q in 𝓝 (project K a), ∃ v ∈ V,
      q = project K (a * P.e.symm (P.axisMap K v)) := by
  let J := (P.axisMap K).comp (imaginary R)
  let B : E →ₗ[ℝ] E := LinearMap.id - J
  have hb : ∀ v, B v ∈ P.lie K := by
    intro v
    rw [← imaginary_zero R]
    change imaginary R (v-P.axisMap K (imaginary R v)) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (imaginary_axis R (imaginary R v)).symm
  obtain ⟨s,hs,hk⟩ := stabilizer_component L hex B hb
  let F (v : E) := P.e.symm (J v) * s v
  have hF : Regular P F id := by
    have he : (fun x => J.toContinuousLinearMap x + B x) = id := by
      funext x
      change J x + (x-J x) = x
      abel
    rw [← he]
    exact (Regular.of_line P J.toContinuousLinearMap).mul hs
  have hQ : Filter.map (project K) (𝓝 a) = 𝓝 (project K a) :=
    QuotientGroup.isOpenMap_coe.map_nhds_eq QuotientGroup.continuous_mk.continuousAt
  have hA : Filter.map (fun b => a * b) (𝓝 1) = 𝓝 a := by
    have he : Filter.map (fun b => a * b) (𝓝 1) = 𝓝 (a * 1) :=
      (Homeomorph.mulLeft a).map_nhds_eq 1
    rwa [mul_one] at he
  rw [← hQ,← hA,← hF.open_at,eventually_map,eventually_map,eventually_map]
  have hi : ContinuousAt (imaginary R) 0 := (imaginary R).continuous_of_finiteDimensional.continuousAt
  have h0 : V ∈ 𝓝 (imaginary R 0) := by rw [map_zero];exact hV
  filter_upwards [hi h0] with v hv
  refine ⟨imaginary R v,hv,?_⟩
  symm
  apply (project_eq K _ _).mpr
  change (a * P.e.symm (J v))⁻¹ * (a * (P.e.symm (J v) * s v)) ∈ K
  rw [← mul_assoc a,inv_mul_cancel_left]
  exact hk _

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
    {A : HolAction P n Y} {Ω : Forms n Y}
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

def CoefficientSmooth (H : D → Forms n Y) (p : D) : Prop :=
  ∀ (c : Patch n Y) (z u v : Coord n), ContDiffAt ℝ ∞ (fun x => H x c z u v) p

def evaluations (n : ℕ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] : Submodule ℝ (Forms n Y → ℝ) :=
  Submodule.span ℝ {f | ∃ (c : Patch n Y) (z u v : Coord n), f = fun T => T c z u v}

omit [BorelSpace Y] [CompactSpace Y] [T2Space Y] [IsManifold 𝓘(ℂ, Coord n) ∞ Y] in
private lemma evaluation_smooth {H : D → Forms n Y} {p : D} (hs : CoefficientSmooth H p)
    {f : Forms n Y → ℝ} (hf : f ∈ evaluations n Y) :
    ContDiffAt ℝ ∞ (f ∘ H) p := by
  unfold evaluations at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c,z,u,v,rfl⟩ := hf
    exact hs c z u v
  | zero => exact contDiffAt_const
  | add f g _ _ h1 h2 => exact h1.add h2
  | smul a f _ h1 => exact contDiffAt_const.smul h1

def slice (A : HolAction P n Y) (Ω : Forms n Y) (a : G)
    (x : P.lie (A.stabilizer Ω)) : Forms n Y :=
  A.orbit Ω (a * P.e.symm (P.axisMap (A.stabilizer Ω) x))

private lemma slice_smooth (h : Kahler Ω) (a : G) :
    CoefficientSmooth (slice A Ω a) 0 := by
  let J := (P.axisMap (A.stabilizer Ω)).toContinuousLinearMap
  intro c z u v
  have h0 : ContDiffAt ℝ ∞
      (fun x => A.orbit Ω (P.e.symm x) (move (A.back a) c) z u v) (J 0) := by
    rw [map_zero]
    exact A.coefficient_at h _ _ _ _
  simp only [slice,A.orbit_mul]
  exact h0.comp 0 J.contDiff.contDiffAt

private def observables (A : HolAction P n Y) (Ω : Forms n Y) (a : G) :
    Submodule ℝ (P.lie (A.stabilizer Ω) →ₗ[ℝ] ℝ) where
  carrier := {l | ∃ f ∈ evaluations n Y, ∀ v,
    HasDerivAt (fun t : ℝ => f (slice A Ω a (t • v))) (l v) 0}
  zero_mem' := by
    refine ⟨0, (evaluations n Y).zero_mem, fun v => ?_⟩
    exact hasDerivAt_const _ _
  add_mem' := by
    rintro f g ⟨F,hF,H⟩ ⟨G,hG,J⟩
    exact ⟨F+G,(evaluations n Y).add_mem hF hG,fun v => (H v).add (J v)⟩
  smul_mem' := by
    rintro t f ⟨F,hF,H⟩
    exact ⟨t • F,(evaluations n Y).smul_mem t hF,fun v => (H v).fun_const_smul t⟩

private lemma enough_observables (A : HolAction P n Y) (h : Kahler Ω)
    (R : P.RealForm (A.stabilizer Ω)) (a : G) :
    observables A Ω a = ⊤ := by
  let k := P.lie (A.stabilizer Ω)
  let J := P.axisMap (A.stabilizer Ω)
  apply top_unique
  suffices hh : ∀ v : k, v ≠ 0 → ∃ l ∈ (observables A Ω a : Set (k →ₗ[ℝ] ℝ)), l v ≠ 0 by
    exact (Submodule.span_eq_top_of_ne_zero hh).symm.le.trans (Submodule.span_le.mpr (by exact fun _ h => h))
  intro v hv
  have hn : A.dF Ω (J v) ≠ 0 := by
    intro he
    have hk : J v ∈ k := by
      change J v ∈ P.lie (A.stabilizer Ω)
      exact (congrArg (fun S : Submodule ℝ E => J v ∈ S) (A.kernel h)).mp he
    exact hv ((imaginary_axis R v).symm.trans ((imaginary_zero R (J v)).mpr hk))
  by_contra hc
  apply hn
  funext c z u w
  let T : k →ₗ[ℝ] Components n Y := (A.dF Ω).comp J
  let l : k →ₗ[ℝ] ℝ :=
    { toFun := fun b => T b c z u w
      map_add' := by intro x y;rw [map_add];rfl
      map_smul' := by intro r x;rw [map_smul];rfl }
  let f : Forms n Y → ℝ := fun B => pull (A.back a⁻¹) B c z u w
  have hf : f ∈ evaluations n Y :=
    Submodule.subset_span (show ∃ (d : Patch n Y) (z u v : Coord n),
      f = fun B => B d z u v from ⟨move (A.back a⁻¹) c,z,u,w,rfl⟩)
  have hl : l ∈ observables A Ω a := by
    refine ⟨f,hf,fun x => ?_⟩
    refine (A.orbit_derivative h (P.line (J x)) c z u w).congr_of_eventuallyEq ?_
    refine Eventually.of_forall ?_
    intro t
    simp only [slice,f,map_smul,← A.orbit_mul,inv_mul_cancel_left]
    rfl
  exact Classical.byContradiction (fun h => hc ⟨l,hl,h⟩)

/-- A coordinate map made from finitely many coefficient evaluations
whose derivative on the transverse slice is the identity. -/
theorem finite_test_coordinates (A : HolAction P n Y) (h : Kahler Ω)
    (R : P.RealForm (A.stabilizer Ω)) (a : G) :
    ∃ φ : Forms n Y → P.lie (A.stabilizer Ω),
      (∀ (H : D → Forms n Y) x, CoefficientSmooth H x → ContDiffAt ℝ ∞ (φ ∘ H) x) ∧
      ContDiffAt ℝ ∞ (φ ∘ slice A Ω a) 0 ∧
      HasFDerivAt (φ ∘ slice A Ω a)
        (ContinuousLinearEquiv.refl ℝ (P.lie (A.stabilizer Ω)) : _ →L[ℝ] _) 0 := by
  classical
  let k := P.lie (A.stabilizer Ω)
  let b := Module.finBasis ℝ k
  let α := Fin (Module.finrank ℝ k)
  have hb (i : α) : b.coord i ∈ observables A Ω a := by
    rw [enough_observables A h R]
    exact Submodule.mem_top
  have hh (i : α) : ∃ f ∈ evaluations n Y, ∀ v : k,
      HasDerivAt (fun t : ℝ => f (slice A Ω a (t • v))) (b.coord i v) 0 := hb i
  choose f hf hd using hh
  let φ : Forms n Y → k := fun w => ∑ i : α, (f i w) • b i
  have sm (H : D → Forms n Y) (x : D) (hs : CoefficientSmooth H x) :
      ContDiffAt ℝ ∞ (φ ∘ H) x := by
    apply ContDiffAt.sum (f := fun i y => f i (H y) • b i)
    intro i _
    exact (evaluation_smooth hs (hf i)).smul contDiffAt_const
  have hp : ContDiffAt ℝ ∞ (φ ∘ slice A Ω a) 0 := by
    apply ContDiffAt.sum (f := fun i y => f i (slice A Ω a y) • b i)
    intro i _
    exact (evaluation_smooth (slice_smooth h a) (hf i)).smul contDiffAt_const
  refine ⟨φ,sm,hp,?_⟩
  let H := φ ∘ slice A Ω a
  have hem : fderiv ℝ H 0 = (ContinuousLinearEquiv.refl ℝ k : k →L[ℝ] k) := by
    apply ContinuousLinearMap.ext
    intro v
    have hlin : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have h0 : HasFDerivAt H (fderiv ℝ H 0) ((0 : ℝ) • v) := by
      rw [zero_smul]
      exact (hp.differentiableAt (by simp)).hasFDerivAt
    have hu : HasDerivAt (fun t : ℝ => H (t • v)) (fderiv ℝ H 0 v) 0 :=
      h0.comp_hasDerivAt (l := H) (0:ℝ) hlin
    have hv : HasDerivAt (fun t : ℝ => H (t • v)) (∑ i, (b.repr v i) • b i) 0 := by
      apply HasDerivAt.fun_sum (A := fun i t => f i (slice A Ω a (t • v)) • b i)
      intro i _
      exact (hd i v).smul_const _
    exact (hu.unique hv).trans (b.sum_repr v)
  rw [← hem]
  exact (hp.differentiableAt (by simp)).hasFDerivAt

variable [T2Space G] [ConnectedSpace G] [FiniteDimensional ℂ E] [ConnectedSpace Y]

/-- Smooth inverse coordinates on a neighborhood in the quotient. The
neighborhood is obtained using the slice, so no lift of a family is needed. -/
theorem transverse_coordinates (A : HolAction P n Y) (h : Kahler Ω)
    (R : P.RealForm (A.stabilizer Ω)) (a : G) :
    ∃ ψ : Forms n Y → P.lie (A.stabilizer Ω),
      ψ (A.orbit Ω a) = 0 ∧
      (∀ (H : D → Forms n Y) x, H x = A.orbit Ω a → CoefficientSmooth H x →
        ContDiffAt ℝ ∞ (ψ ∘ H) x) ∧
      (∀ᶠ q in 𝓝 (project (A.stabilizer Ω) a),
        q = project (A.stabilizer Ω) (a *
          P.e.symm (P.axisMap (A.stabilizer Ω) (ψ (formOrbit A Ω q))))) := by
  obtain ⟨L⟩ := exponential_nonempty P
  obtain ⟨φ,hs,hp,hd⟩ := finite_test_coordinates (D := D) A h R a
  let k := P.lie (A.stabilizer Ω)
  let T := φ ∘ slice A Ω a
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let r := hp.localInverse hd hn
  have h0 : T 0 = φ (A.orbit Ω a) := by
    simp only [T,Function.comp_apply,slice,map_zero,P.symm_zero,mul_one]
  have h1 : r (T 0) = 0 := hp.localInverse_apply_image hd hn
  have h2 : ContDiffAt ℝ ∞ r (T 0) := hp.to_localInverse hd hn
  have h3 : ∀ᶠ v in 𝓝 (0:k), r (T v) = v :=
    (hp.hasStrictFDerivAt hd hn).eventually_left_inverse
  refine ⟨r ∘ φ,?_,?_,?_⟩
  · exact (congrArg r h0.symm).trans h1
  · intro H x hx hh
    have ht : ContDiffAt ℝ ∞ r ((φ ∘ H) x) := by
      rw [Function.comp_apply,hx,← h0]
      exact h2
    exact ht.comp _ (hs H x hh)
  · have hex (Z : E) (hz : Z ∈ k) : ∀ t : ℝ, L.exp (t • Z) ∈ A.stabilizer Ω :=
      (A.exp_iff h L Z).mp (A.dF_lie h hz)
    filter_upwards [slice_neighborhood L hex R a (V := {v | r (T v) = v}) h3] with q hq
    obtain ⟨v,hv,rfl⟩ := hq
    rw [formOrbit_project]
    exact congrArg (fun u : k => project (A.stabilizer Ω)
      (a * P.e.symm (P.axisMap (A.stabilizer Ω) u))) (show r (T v) = v from hv).symm

/-- A continuous map to the homogeneous space is smooth whenever the
corresponding family of Kähler forms is coefficientwise smooth. -/
theorem plotAt_of_coefficients (A : HolAction P n Y) (h : Kahler Ω)
    (R : P.RealForm (A.stabilizer Ω))
    {p : D → G ⧸ A.stabilizer Ω} {x : D} (hc : ContinuousAt p x)
    (hp : CoefficientSmooth (formOrbit A Ω ∘ p) x) : P.PlotAt p x := by
  let a := rep (p x)
  have he : project (A.stabilizer Ω) a = p x := project_rep _
  let H := formOrbit A Ω ∘ p
  have he' : H x = A.orbit Ω a := rfl
  obtain ⟨ψ,h0,hs,hr⟩ := transverse_coordinates (D := D) A h R a
  let Z := (P.axisMap (A.stabilizer Ω)).toContinuousLinearMap
  let z := Z ∘ ψ ∘ H
  have hz : ContDiffAt ℝ ∞ z x := Z.contDiff.contDiffAt.comp x (hs H x he' hp)
  have hz0 : z x = 0 := by simp only [z,Function.comp_apply,he',h0,map_zero]
  have hmem : z x ∈ P.e.target := hz0.symm ▸ P.zero_mem
  let s := fun y => a * P.e.symm (z y)
  have hs0 : s x = a := by simp only [s,hz0,P.symm_zero,mul_one]
  refine ⟨s,⟨continuousAt_const.mul ((P.e.continuousAt_symm hmem).comp hz.continuousAt),?_⟩,?_⟩
  · apply hz.congr_of_eventuallyEq
    filter_upwards [hz.continuousAt (P.e.open_target.mem_nhds hmem)] with y hy
    rw [hs0]
    change P.e (a⁻¹ * (a * P.e.symm (z y))) = z y
    rw [inv_mul_cancel_left,P.e.right_inv hy]
  · rw [he] at hr
    exact hc.eventually hr

end

set_option maxSynthPendingDepth 6
/-! Compactness of metric transporters in the HolAction presentation.
This is the patch argument of OrbitPatchCharts, OrbitMetricControl
and ClosedOrbitQuotientMap, now universe-polymorphic and using only
joint continuity of metric coefficients, so that no choice of a
representing cubical cocycle is needed. -/
namespace MetricLimits
open OrbitLimits Metric
variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y]

private def back (c : Patch n Y) : Y → Coord n := c.inverse.choose

private theorem back_left (c : Patch n Y) {z : Coord n} (hz : z ∈ c.dom) :
    back c (c.param z) = z := (c.inverse.choose_spec z hz).1

private theorem backData (c : Patch n Y) {y : Y} (hy : y ∈ c.param '' c.dom) :
    back c y ∈ c.dom ∧ c.param (back c y) = y ∧
    MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) (back c) y := by
  obtain ⟨z,hz,rfl⟩ := hy
  refine ⟨?_,congrArg c.param (back_left c hz),(c.inverse.choose_spec z hz).2⟩
  rw [back_left c hz]
  exact hz

private theorem openPatchImage (c : Patch n Y) {U : Set (Coord n)}
    (ho : IsOpen U) (hu : U ⊆ c.dom) : IsOpen (c.param '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have hi : c.param z ∈ c.param '' c.dom := ⟨z,hu hz,rfl⟩
  have hh : back c (c.param z) ∈ U := by
    rw [back_left c (hu hz)]
    exact hz
  filter_upwards [c.openImage.mem_nhds hi,
    (backData c hi).2.2.continuousAt (ho.mem_nhds hh)] with y hy hb
  exact ⟨back c y,hb,(backData c hy).2.1⟩

private theorem cover [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [BorelSpace Y] (y : Y) :
    ∃ c : Patch n Y, y ∈ c.param '' c.dom := by
  classical
  let e := chartAt (Coord n) y
  have hchart : e.MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) :=
    mdifferentiable_chart y
  let p : Coord n → Y := fun z => if z ∈ e.target then e.symm z else y
  have hp (z : Coord n) (hz : z ∈ e.target) : p z = e.symm z := ite_eq_left hz
  have him : p '' e.target = e.source := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [hp z hz]
      exact e.map_target hz
    · intro hx
      exact ⟨e x,e.map_source hx,(hp _ (e.map_source hx)).trans (e.left_inv hx)⟩
  have hm : Measurable p := by
    refine measurable_of_isOpen ?_
    intro S hS
    have ho : IsOpen (e.target ∩ e.symm ⁻¹' S) := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      exact inter_mem (e.open_target.mem_nhds hz.1)
        ((e.symm.continuousAt hz.1) (hS.mem_nhds hz.2))
    by_cases h : y ∈ S
    · have he : p ⁻¹' S = (e.target ∩ e.symm ⁻¹' S) ∪ e.targetᶜ := by
        ext z
        by_cases hz : z ∈ e.target <;> simp [p,hz,h]
      rw [he]
      exact ho.measurableSet.union e.open_target.measurableSet.compl
    · have he : p ⁻¹' S = e.target ∩ e.symm ⁻¹' S := by
        ext z
        by_cases hz : z ∈ e.target <;> simp [p,hz,h]
      rw [he]
      exact ho.measurableSet
  have hc : Continuous (@complexify n) := by
    apply continuous_pi
    intro i
    exact (Complex.continuous_ofReal.comp (continuous_apply (i,false))).add
      ((Complex.continuous_ofReal.comp (continuous_apply (i,true))).mul continuous_const)
  have hol (z) (hz : z ∈ e.target) :
      MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) p z := by
    have hh : MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) e.symm z :=
      hchart.mdifferentiableAt_symm hz
    apply hh.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with u hu
    exact hp u hu
  have inv : ∃ r : Y → Coord n, ∀ z ∈ e.target, r (p z) = z ∧
      MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) r (p z) := by
    refine ⟨e,?_⟩
    intro z hz
    rw [hp z hz]
    exact ⟨e.right_inv hz,hchart.mdifferentiableAt (e.map_target hz)⟩
  have hoi : IsOpen (p '' e.target) := him.symm ▸ e.open_source
  let c : Patch n Y := ⟨e.target,p,e.open_target,hoi,hm.comp hc.measurable,hol,inv⟩
  refine ⟨c,?_⟩
  change y ∈ p '' e.target
  rw [him]
  exact mem_chart_source _ _

private def expression (a : Y → Y) (c d : Patch n Y) (z : Coord n) : Coord n :=
  back d (a (c.param z))

private theorem expressionDiff (a : Bihol n Y) (c d : Patch n Y) {z : Coord n}
    (hz : z ∈ c.dom) (hy : a.e (c.param z) ∈ d.param '' d.dom) :
    DifferentiableAt ℂ (expression a.e c d) z := by
  have h := (backData d hy).2.2.comp z ((a.hol _).comp z (c.hol _ hz))
  exact mdifferentiableAt_iff_differentiableAt.mp h

variable [BorelSpace Y]

private def transport (x : Bilinear n × (Coord n →L[ℝ] Coord n)) : Bilinear n :=
  ((ContinuousLinearMap.compL ℝ (Coord n) (Coord n) ℝ).flip x.2).comp
    (x.1.comp x.2)

private theorem coefficientLaw (a : Bihol n Y) (c d : Patch n Y)
    {u : Forms n Y} (hu : Kahler u) {z : Coord n}
    (hz : z ∈ c.dom) (hy : a.e (c.param z) ∈ d.param '' d.dom) :
    pull a u c z = transport (u d (expression a.e c d z),
      fderiv ℝ (expression a.e c d) z) := by
  have hd := expressionDiff a c d hz hy
  have hc : ContinuousAt (fun t => a.e (c.param t)) z :=
    a.e.continuous.continuousAt.comp (c.hol z hz).continuousAt
  have he : ∀ᶠ t in 𝓝 z, (move a c).param t = d.param (expression a.e c d t) := by
    filter_upwards [hc (d.openImage.mem_nhds hy)] with t ht
    exact (backData d ht).2.1.symm
  have ht := hu.2 (move a c) d z (expression a.e c d) hz
    (backData d hy).1 hd he
  change u (move a c) z = _
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  exact ht v w

private theorem positiveLaw (a : Bihol n Y) (c d : Patch n Y)
    {u : Forms n Y} (hu : Kahler u) {z : Coord n}
    (hz : z ∈ c.dom) (hy : a.e (c.param z) ∈ d.param '' d.dom) (v : Coord n) :
    let D := fderiv ℝ (expression a.e c d) z
    u d (expression a.e c d z) (D v) (Complex.I • D v) =
      pull a u c z v (Complex.I • v) := by
  have hd := expressionDiff a c d hz hy
  have he : fderiv ℝ (expression a.e c d) z (Complex.I • v) =
      Complex.I • fderiv ℝ (expression a.e c d) z v := by
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact map_smul (fderiv ℂ (expression a.e c d) z) Complex.I v
  rw [coefficientLaw a c d hu hz hy]
  change _ = u d (expression a.e c d z)
    (fderiv ℝ (expression a.e c d) z v)
    (fderiv ℝ (expression a.e c d) z (Complex.I • v))
  rw [he]


private theorem localBound (A B : Bilinear n)
    (hA : ∀ v : Coord n, v ≠ 0 → 0 < A v (Complex.I • v)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in 𝓝 (A,B), ∀ D : Coord n →L[ℝ] Coord n,
      (∀ v, p.1 (D v) (Complex.I • D v) = p.2 v (Complex.I • v)) → ‖D‖ ≤ M := by
  let S := sphere (0 : Coord n) 1
  have hk : IsCompact (S ×ˢ S) := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  have ht : ∀ᶠ p in 𝓝 ((0 : ℝ),A,B), ∀ v ∈ S ×ˢ S,
      p.1^2 * p.2.2 v.1 (Complex.I • v.1) < p.2.1 v.2 (Complex.I • v.2) := by
    apply tube hk
    intro v hv
    have hn : v.2 ≠ 0 := by
      have he : ‖v.2‖ = 1 := by
        simpa only [S,mem_sphere,dist_zero_right] using hv.2
      exact norm_ne_zero_iff.mp (he ▸ one_ne_zero)
    have h1 : Continuous (fun q : (ℝ × Bilinear n × Bilinear n) × (Coord n × Coord n) =>
        q.1.1^2 * q.1.2.2 q.2.1 (Complex.I • q.2.1)) := by fun_prop
    have h2 : Continuous (fun q : (ℝ × Bilinear n × Bilinear n) × (Coord n × Coord n) =>
        q.1.2.1 q.2.2 (Complex.I • q.2.2)) := by fun_prop
    rw [← nhds_prod_eq]
    apply (isOpen_lt h1 h2).mem_nhds
    change (0 : ℝ)^2 * B v.1 (Complex.I • v.1) < A v.2 (Complex.I • v.2)
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using hA v.2 hn
  rw [nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp ht
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r⁻¹,inv_pos.mpr hr,?_⟩
  filter_upwards [hV] with p hp D hD
  apply opBound D (inv_pos.mpr hr).le
  intro v hv
  by_contra! hb
  have hn := (inv_pos.mpr hr).trans hb
  let t := ‖D v‖⁻¹
  have ht0 : 0 < t := inv_pos.mpr hn
  have htr : t < r := (inv_lt_comm₀ hn hr).mpr hb
  have htu : t ∈ U := by
    apply hr'
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht0]
    exact htr
  have hv' : v ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using hv
  have hw : t • D v ∈ S := by
    change _ ∈ sphere (0 : Coord n) 1
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht0]
    exact inv_mul_cancel₀ hn.ne'
  have he := hUV (show (t,p) ∈ U ×ˢ V from ⟨htu,hp⟩) (v,t • D v) ⟨hv',hw⟩
  change t^2 * p.2 v (Complex.I • v) < p.1 (t • D v) (Complex.I • (t • D v)) at he
  rw [smul_comm Complex.I t (D v),map_smul p.1 t (D v),
    smul_apply,map_smul (p.1 (D v)) t (Complex.I • D v),
    smul_eq_mul,smul_eq_mul,hD v,pow_two,mul_assoc] at he
  exact lt_irrefl _ he

omit [BorelSpace Y] in
private theorem stay [T2Space Y] (a : Bihol n Y) (c d : Patch n Y)
    (x y : Coord n) {r s M : ℝ} (_hr : 0 < r) (hs : 0 < s) (hM : 0 < M)
    (hc : closedBall x r ⊆ c.dom) (hd : closedBall y s ⊆ d.dom)
    (hsize : M*r < s/4)
    (hstart : a.e (c.param x) ∈ d.param '' ball y (s/4))
    (hder : ∀ u ∈ closedBall x r, a.e (c.param u) ∈ d.param '' ball y s →
      ‖fderiv ℝ (expression a.e c d) u‖ ≤ M) :
    ∀ u ∈ closedBall x r, a.e (c.param u) ∈ d.param '' ball y s := by
  let f (u : Coord n) := a.e (c.param u)
  let W := d.param '' ball y s
  let K := closedBall x r
  let Bad := K ∩ f ⁻¹' Wᶜ
  have hW : IsOpen W := openPatchImage d isOpen_ball
    (fun _ hu => hd (ball_subset_closedBall hu))
  have hf (u) (hu : u ∈ K) : ContinuousAt f u :=
    a.e.continuous.continuousAt.comp (c.hol u (hc hu)).continuousAt
  have hbad : IsClosed Bad := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    by_cases hk : u ∈ K
    · have hw : f u ∈ W := by
        by_contra hn
        exact hu ⟨hk,hn⟩
      have hpre : f ⁻¹' W ∈ 𝓝 u := hf u hk (hW.mem_nhds hw)
      exact mem_of_superset hpre (fun _ h h' => h'.2 h)
    · have hk' : IsClosed K := isClosed_closedBall
      exact mem_of_superset (hk'.isOpen_compl.mem_nhds hk) (fun _ h h' => h h'.1)
  have hbk : IsCompact Bad := (isCompact_closedBall x r).of_isClosed_subset
    hbad Set.inter_subset_left
  obtain ⟨z,hz,he⟩ := hstart
  have hz' := mem_ball.mp hz
  have hzdom := hd (mem_closedBall.mpr (show dist z y ≤ s by linarith))
  have hxW : f x ∈ W := ⟨z,mem_ball.mpr (by linarith),he⟩
  have hcenter : dist (expression a.e c d x) y < s/4 := by
    change dist (back d (a.e (c.param x))) y < s/4
    rw [← he,back_left d hzdom]
    exact hz'
  intro u hu
  by_contra hn
  have hne : Bad.Nonempty := ⟨u,hu,hn⟩
  obtain ⟨b,hb,hmin⟩ := hbk.exists_isMinOn hne
    (show ContinuousOn (fun z => dist z x) Bad from
      (continuous_id.dist continuous_const).continuousOn)
  let ρ := dist b x
  have hρ : 0 < ρ := by
    apply dist_pos.mpr
    intro heq
    exact hb.2 (heq.symm ▸ hxW)
  have hρr : ρ ≤ r := mem_closedBall.mp hb.1
  have hk (v) (hv : v ∈ ball x ρ) : v ∈ K :=
    mem_closedBall.mpr ((mem_ball.mp hv).le.trans hρr)
  have hw (v) (hv : v ∈ ball x ρ) : f v ∈ W := by
    by_contra h
    have hbb : v ∈ Bad := ⟨hk v hv,h⟩
    have hle : dist b x ≤ dist v x := hmin hbb
    exact (not_le_of_gt (mem_ball.mp hv)) hle
  have him (v) (hv : v ∈ ball x ρ) : f v ∈ d.param '' d.dom := by
    obtain ⟨t,ht,het⟩ := hw v hv
    exact ⟨t,hd (ball_subset_closedBall ht),het⟩
  have hdf (v) (hv : v ∈ ball x ρ) :
      DifferentiableAt ℝ (expression a.e c d) v :=
    (expressionDiff a c d (hc (hk v hv)) (him v hv)).restrictScalars ℝ
  have hbd (v) (hv : v ∈ ball x ρ) :
      ‖fderiv ℝ (expression a.e c d) v‖ ≤ M := hder v (hk v hv) (hw v hv)
  let C := d.param '' closedBall y (s/2)
  have hsmall (v) (hv : v ∈ ball x ρ) : f v ∈ C := by
    have hm := (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le
      hdf hbd (mem_ball_self hρ) hv
    have hm' : dist (expression a.e c d v) (expression a.e c d x) ≤ M * dist v x := by
      simpa only [dist_eq_norm] using hm
    have hxr : dist v x ≤ r := mem_closedBall.mp (hk v hv)
    have hle := mul_le_mul_of_nonneg_left hxr hM.le
    have htri := dist_triangle (expression a.e c d v) (expression a.e c d x) y
    refine ⟨expression a.e c d v,mem_closedBall.mpr ?_,(backData d (him v hv)).2.1⟩
    linarith
  have hC : IsClosed C := by
    have hcc : ContinuousOn d.param (closedBall y (s/2)) := by
      intro v hv
      have hle := mem_closedBall.mp hv
      exact (d.hol v (hd (mem_closedBall.mpr (by linarith)))).continuousAt.continuousWithinAt
    exact ((isCompact_closedBall y (s/2)).image_of_continuousOn hcc).isClosed
  have hsub : C ⊆ W := by
    rintro _ ⟨v,hv,rfl⟩
    have hle := mem_closedBall.mp hv
    exact ⟨v,mem_ball.mpr (by linarith),rfl⟩
  have hbc : f b ∉ C := fun h => hb.2 (hsub h)
  have hcl : b ∈ closure (ball x ρ) := by
    rw [closure_ball x hρ.ne']
    exact mem_closedBall.mpr le_rfl
  have hnb : f ⁻¹' Cᶜ ∈ 𝓝 b := hf b hb.1 (hC.isOpen_compl.mem_nhds hbc)
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp hcl _ hnb
  exact hv (hsmall v hv')


def Converges {ι : Type*} (l : Filter ι) (U : ι → Forms n Y) (u : Forms n Y) : Prop :=
  ∀ (c : Patch n Y) z, z ∈ c.dom →
    Tendsto (fun p : ι × Coord n => U p.1 c p.2) (l ×ˢ 𝓝 z) (𝓝 (u c z))

private theorem jointEvaluation [T2Space Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y]
    {ι : Type*} {l : Filter ι} (a : ι → Bihol n Y) (g : Y → Y)
    (U V : ι → Forms n Y) (u v : Forms n Y)
    (hu : Kahler u) (hu' : ∀ i, Kahler (U i))
    (he : ∀ i, V i = pull (a i) (U i))
    (hg : ∀ x, Tendsto (fun i => (a i).e x) l (𝓝 (g x))) :
    Converges l U u → Converges l V v → ∀ x,
      Tendsto (fun p : ι × Y => (a p.1).e p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  intro hU hV x S hS
  obtain ⟨c,z,hz,hzx⟩ := cover (n := n) x
  obtain ⟨d,y,hy,hyg⟩ := cover (n := n) (g x)
  have hpos : ∀ w : Coord n, w ≠ 0 → 0 < u d y w (Complex.I • w) :=
    ((hu.1 d).2.2 y hy).2.2.1
  obtain ⟨M,hM,hbound⟩ := localBound (u d y) (v c z) hpos
  let L := l ×ˢ (𝓝 z ×ˢ 𝓝 y)
  have ht : Tendsto (fun p : ι × Coord n × Coord n =>
      ((U p.1) d p.2.2,(V p.1) c p.2.1)) L
      (𝓝 (u d y,v c z)) :=
    ((hU d y hy).comp (tendsto_fst.prodMk
      (tendsto_snd.comp tendsto_snd))).prodMk_nhds
      ((hV c z hz).comp (tendsto_fst.prodMk
        (tendsto_fst.comp tendsto_snd)))
  obtain ⟨I,hI,T,hT,hIT⟩ := Filter.mem_prod_iff.mp (ht.eventually hbound)
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := Filter.mem_prod_iff.mp hT
  have hys : d.param y ∈ S := hyg.symm ▸ mem_of_mem_nhds hS
  have hSy : S ∈ 𝓝 (d.param y) := by rw [hyg]; exact hS
  obtain ⟨s,hs,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hQ (inter_mem (d.openDom.mem_nhds hy) ((d.hol y hy).continuousAt hSy)))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hP (c.openDom.mem_nhds hz))
  let R := min r (s/8/M)
  have hR : 0 < R := lt_min hr (div_pos (by positivity) hM)
  have hsize : M*R < s/4 := by
    have hh : R*M ≤ s/8 := (le_div_iff₀ hM).mp (min_le_right _ _)
    rw [mul_comm M R]
    linarith only [hh,hs]
  have hR' : closedBall z R ⊆ closedBall z r :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hc : closedBall z R ⊆ c.dom := fun _ h => (hr' (hR' h)).2
  have hd : closedBall y s ⊆ d.dom := fun _ h => (hs' h).2.1
  have hsmall : ball y (s/4) ⊆ d.dom := by
    intro t ht'
    have hh := mem_ball.mp ht'
    exact hd (mem_closedBall.mpr (by linarith))
  have hop := openPatchImage d isOpen_ball hsmall
  have hstart : ∀ᶠ i in l, (a i).e (c.param z) ∈ d.param '' ball y (s/4) := by
    rw [hzx]
    exact hg x (hop.mem_nhds ⟨y,mem_ball_self (by positivity),hyg⟩)
  have hsource := openPatchImage c isOpen_ball
    (show ball z R ⊆ c.dom from fun _ h => hc (ball_subset_closedBall h))
  have hsz : x ∈ c.param '' ball z R := ⟨z,mem_ball_self hR,hzx⟩
  change {p : ι × Y | (a p.1).e p.2 ∈ S} ∈ l ×ˢ 𝓝 x
  refine mem_of_superset (rectangle (inter_mem hI hstart) (hsource.mem_nhds hsz)) ?_
  rintro ⟨i,b⟩ ⟨⟨hi,hi'⟩,⟨q,hq,rfl⟩⟩
  have hder (t) (ht' : t ∈ closedBall z R)
      (hm : (a i).e (c.param t) ∈ d.param '' ball y s) :
      ‖fderiv ℝ (expression (a i).e c d) t‖ ≤ M := by
    obtain ⟨w,hw,hew⟩ := hm
    have hw' := ball_subset_closedBall hw
    have hwdom := hd hw'
    have hq' := hPQ (show (t,w) ∈ P ×ˢ Q from
      ⟨(hr' (hR' ht')).1,(hs' hw').1⟩)
    have hb := hIT (show (i,t,w) ∈ I ×ˢ T from ⟨hi,hq'⟩)
    apply hb
    intro e
    have hl := positiveLaw (a i) c d (hu' i) (hc ht')
      (show (a i).e (c.param t) ∈ d.param '' d.dom from ⟨w,hwdom,hew⟩) e
    have hex : expression (a i).e c d t = w := by
      unfold expression
      rw [← hew,back_left d hwdom]
    dsimp only at hl
    rw [hex,← he i] at hl
    exact hl
  obtain ⟨w,hw,hew⟩ := stay (a i) c d z y hR hs hM hc hd hsize hi' hder
    q (ball_subset_closedBall hq)
  change (a i).e (c.param q) ∈ S
  rw [← hew]
  exact (hs' (ball_subset_closedBall hw)).2.2

private theorem continuousLimit {ι Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] {l : Filter ι} [l.NeBot] (u : ι → Y → Y) (g : Y → Y)
    (h : ∀ x, Tendsto (fun p : ι × Y => u p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x S hS
  obtain ⟨C,hC,hCc,hCS⟩ := exists_mem_nhds_isClosed_subset hS
  have hnear : {p : ι × Y | u p.1 p.2 ∈ C} ∈ l ×ˢ 𝓝 x := h x hC
  obtain ⟨I,hI,U,hU,hIU⟩ := Filter.mem_prod_iff.mp hnear
  change g ⁻¹' S ∈ 𝓝 x
  refine mem_of_superset hU ?_
  intro y hy
  apply hCS
  apply hCc.mem_of_tendsto (freeze (h y))
  filter_upwards [hI] with i hi
  exact hIU (show (i,y) ∈ I ×ˢ U from ⟨hi,hy⟩)

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [T2Space Y] [CompactSpace Y]
private theorem holomorphicLimit {ι : Type*} {l : Filter ι} [l.NeBot]
    (a : ι → Bihol n Y) (g : Y → Y)
    (h : ∀ x, Tendsto (fun p : ι × Y => (a p.1).e p.2)
      (l ×ˢ 𝓝 x) (𝓝 (g x))) :
    MDifferentiable 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) g := by
  have hg := continuousLimit (fun i => (a i).e) g h
  intro x
  obtain ⟨c,hcx⟩ := cover (n := n) x
  obtain ⟨d,hdx⟩ := cover (n := n) (g x)
  let z := back c x
  have hz : z ∈ c.dom := (backData c hcx).1
  have hzx : c.param z = x := (backData c hcx).2.1
  have hgy : g (c.param z) ∈ d.param '' d.dom := by rw [hzx]; exact hdx
  let f (i : ι) := expression (a i).e c d
  let k := expression g c d
  have ht (y : Coord n) (hy : y ∈ c.dom) :
      Tendsto (fun p : ι × Coord n => (a p.1).e (c.param p.2))
        (l ×ˢ 𝓝 y) (𝓝 (g (c.param y))) :=
    (h (c.param y)).comp (tendsto_fst.prodMk
      ((c.hol _ hy).continuousAt.tendsto.comp tendsto_snd))
  have hnear : ∀ᶠ y in 𝓝 z, y ∈ c.dom ∧ g (c.param y) ∈ d.param '' d.dom := by
    have hc : ContinuousAt (g ∘ c.param) z :=
      hg.continuousAt.comp (c.hol _ hz).continuousAt
    have hin : ∀ᶠ y in 𝓝 z, y ∈ c.dom := c.openDom.mem_nhds hz
    have hout : ∀ᶠ y in 𝓝 z, g (c.param y) ∈ d.param '' d.dom :=
      hc (d.openImage.mem_nhds hgy)
    exact hin.and hout
  have hl : ∀ᶠ y in 𝓝 z, Tendsto (fun p : ι × Coord n => f p.1 p.2)
      (l ×ˢ 𝓝 y) (𝓝 (k y)) := by
    filter_upwards [hnear] with y hy
    exact (backData d hy.2).2.2.continuousAt.tendsto.comp (ht y hy.1)
  have hd : ∀ᶠ p in l ×ˢ 𝓝 z, DifferentiableAt ℂ (f p.1) p.2 := by
    filter_upwards [tendsto_snd.eventually (c.openDom.mem_nhds hz),
      (ht z hz).eventually (d.openImage.mem_nhds hgy)] with p hp hp'
    exact expressionDiff (a p.1) c d hp hp'
  have hk : MDifferentiableAt 𝓘(ℂ,Coord n) 𝓘(ℂ,Coord n) k z :=
    mdifferentiableAt_iff_differentiableAt.mpr (jointLimit l f k z hl hd).1
  have hdk : k z ∈ d.dom := (backData d hgy).1
  have hm := ((d.hol _ hdk).comp z hk).comp x (backData c hcx).2.2
  apply hm.congr_of_eventuallyEq
  filter_upwards [c.openImage.mem_nhds hcx,
    hg.continuousAt (d.openImage.mem_nhds hdx)] with y hy hy'
  change g y = d.param (back d (g (c.param (back c y))))
  rw [(backData c hy).2.1,(backData d hy').2.1]


variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {P : LieChart G E} [ConnectedSpace Y] {Ω : Forms n Y}

private lemma pull_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (A : HolAction P n Y) (h : Kahler Ω) (g : ι → G) (a : G)
    (ht : Converges l (fun i => A.orbit Ω (g i)) (A.orbit Ω a))
    (b c : Y → Y)
    (hb : ∀ x, Tendsto (fun i => (A.back (g i)).e x) l (𝓝 (b x)))
    (hc : ∀ x, Tendsto (fun i => (A.back (g i)).e.symm x) l (𝓝 (c x))) :
    ∃ u : G, Tendsto g l (𝓝 u) ∧ project (A.stabilizer Ω) u = project (A.stabilizer Ω) a := by
  let f := fun i => A.back (g i)
  let k := fun i => reverseBihol (f i)
  have hk (i : ι) : Ω = pull (k i) (A.orbit Ω (g i)) := by
    funext d
    change Ω d = Ω (move (f i) (move (k i) d))
    apply congrArg Ω
    symm
    apply Patch.ext
    · rfl
    funext z
    exact (f i).e.apply_symm_apply _
  have hbase : Converges l (fun _ : ι => Ω) Ω := by
    intro d z hz
    exact ((h.1 d).1.contDiffAt (d.openDom.mem_nhds hz)).continuousAt.tendsto.comp tendsto_snd
  have hB := jointEvaluation f b (fun _ : ι => Ω) (fun i => A.orbit Ω (g i))
    Ω (A.orbit Ω a) h (fun _ => h) (fun _ => rfl) hb hbase ht
  have hC := jointEvaluation k c (fun i => A.orbit Ω (g i)) (fun _ : ι => Ω)
    (A.orbit Ω a) Ω (orbit_preserves_periods A h a).1
    (fun i => (orbit_preserves_periods A h (g i)).1) hk hc ht hbase
  have left (x : Y) : c (b x) = x := by
    have ht' := (hC (b x)).comp (tendsto_id.prodMk (hb x))
    have hu : Tendsto (fun i : ι => (k i).e ((f i).e x)) l (𝓝 x) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun i => ((f i).e.symm_apply_apply x).symm
    exact tendsto_nhds_unique ht' hu
  have right (x : Y) : b (c x) = x := by
    have ht' := (hB (c x)).comp (tendsto_id.prodMk (hc x))
    have hu : Tendsto (fun i : ι => (f i).e ((k i).e x)) l (𝓝 x) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun i => ((f i).e.apply_symm_apply x).symm
    exact tendsto_nhds_unique ht' hu
  let e : Y ≃ₜ Y :=
    { toEquiv := ⟨b,c,left,right⟩
      continuous_toFun := continuousLimit (fun i => (f i).e) b hB
      continuous_invFun := continuousLimit (fun i => (k i).e) c hC }
  let d : Bihol n Y := ⟨e,holomorphicLimit f b hB,holomorphicLimit k c hC⟩
  let F : G → C(Y,Y) := fun v => underlyingMap (A.back v)
  have hd : Tendsto (F ∘ g) l (𝓝 (underlyingMap d)) := by
    apply ContinuousMap.tendsto_nhds_compactOpen.mpr
    intro K hK U hU hKU
    exact tube hK (fun i y => (f i).e y ∈ U)
      (fun y hy => hB y (hU.mem_nhds (hKU hy)))
  have hm : underlyingMap d ∈ closure (Set.range F) :=
    mem_closure_of_tendsto hd (Eventually.of_forall fun i => ⟨g i,rfl⟩)
  have hz : AutZero d := by
    let S := insert (underlyingMap d) (Set.range F)
    have hs : IsPreconnected S := (isPreconnected_range A.embedding.continuous).subset_closure
      (Set.subset_insert _ _) (Set.insert_subset hm subset_closure)
    refine ⟨S,hs,?_,?_,Set.mem_insert _ _⟩
    · rintro _ (rfl|⟨v,rfl⟩)
      · exact ⟨d,rfl⟩
      · exact ⟨A.back v,rfl⟩
    · refine Set.mem_insert_of_mem _ ⟨1,?_⟩
      exact ContinuousMap.ext A.one
  obtain ⟨u,hu⟩ := A.closed d hz hm
  have hg : Tendsto g l (𝓝 u) := by
    have he : F u = underlyingMap d :=
      ContinuousMap.ext (fun y => congrArg (fun q : Y ≃ₜ Y => q y) hu)
    apply A.embedding.tendsto_nhds_iff.mpr
    change Tendsto (F ∘ g) l (𝓝 (F u))
    rw [he]
    exact hd
  refine ⟨u,hg,?_⟩
  have he : A.orbit Ω u = A.orbit Ω a := by
    funext C z
    by_cases hz : z ∈ C.dom
    · apply ContinuousLinearMap.ext
      intro v
      apply ContinuousLinearMap.ext
      intro w
      let β := fun i => u⁻¹ * g i
      have hβ : Tendsto β l (𝓝 1) := by
        simpa only [inv_mul_cancel] using (tendsto_const_nhds (x := u⁻¹)).mul hg
      have hγ : Tendsto (P.e ∘ β) l (𝓝 0) := by
        rw [← P.centre]
        exact (P.e.continuousAt P.one_mem).tendsto.comp hβ
      have htest : Tendsto (fun i => A.orbit Ω (g i) C z v w) l (𝓝 (A.orbit Ω u C z v w)) := by
        have hv := (A.coefficient_at h (move (A.back u) C) z v w).continuousAt.tendsto.comp hγ
        simp only [P.symm_zero,A.orbit_one] at hv
        apply hv.congr'
        filter_upwards [hβ (P.e.open_source.mem_nhds P.one_mem)] with i hi
        change pull (A.back u) (A.orbit Ω (P.e.symm (P.e (β i)))) C z v w = _
        rw [P.e.left_inv hi,← A.orbit_mul]
        simp only [β,mul_inv_cancel_left]
      have hfix : Tendsto (fun i => A.orbit Ω (g i) C z) l (𝓝 (A.orbit Ω a C z)) :=
        (ht C z hz).comp (tendsto_id.prodMk tendsto_const_nhds)
      have hvw : Continuous (fun B : Bilinear n => B v w) := by fun_prop
      exact tendsto_nhds_unique htest ((hvw.tendsto _).comp hfix)
    · rw [((orbit_preserves_periods A h u).1.1 C).2.1 z hz,
         ((orbit_preserves_periods A h a).1.1 C).2.1 z hz]
  apply (project_eq _ _ _).mpr
  change A.orbit Ω (u⁻¹ * a) = Ω
  rw [A.orbit_mul,← he,← A.orbit_mul,inv_mul_cancel,A.orbit_one]
private lemma bilinear_limit {ι : Type*} {l : Filter ι} (T : ι → Bilinear n) (b : Bilinear n)
    (ht : ∀ v w : Coord n, Tendsto (fun i => T i v w) l (𝓝 (b v w))) :
    Tendsto T l (𝓝 b) := by
  let J : Bilinear n →ₗ[ℝ] (Coord n → Coord n → ℝ) :=
    { toFun := fun B v w => B v w
      map_add' := by intro B D;rfl
      map_smul' := by intro r B;rfl }
  have hk : LinearMap.ker J = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro B D he
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    exact congrFun (congrFun he v) w
  apply (LinearMap.isClosedEmbedding_of_injective hk).isEmbedding.tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr (fun v => tendsto_pi_nhds.mpr (ht v))


private lemma compact_extract {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    [CompactSpace W] {x : X} {F : Set X} (hf : x ∈ closure F) (f : ↥F → W) :
    ∃ (l : Filter ↥F) (w : W), l.NeBot ∧
      Tendsto (fun i => i.val) l (𝓝 x) ∧ Tendsto f l (𝓝 w) := by
  let m : ↥F → X × W := fun i => (i.val,f i)
  have hinc : F ⊆ Prod.fst '' closure (Set.range m) := by
    intro y hy
    exact ⟨m ⟨y,hy⟩,subset_closure ⟨⟨y,hy⟩,rfl⟩,rfl⟩
  have hproj : x ∈ Prod.fst '' closure (Set.range m) :=
    closure_minimal hinc (isClosedMap_fst_of_compactSpace _ isClosed_closure) hf
  obtain ⟨⟨ξ,w⟩,hp,he⟩ := hproj
  change ξ = x at he
  subst ξ
  let l := comap m (𝓝 (x,w))
  have hm : Tendsto m l (𝓝 (x,w)) := tendsto_comap
  refine ⟨l,w,?_,(continuous_fst.tendsto (x,w)).comp hm,(continuous_snd.tendsto (x,w)).comp hm⟩
  constructor
  intro hbot
  have he : (∅ : Set ↥F) ∈ l := by rw [hbot]; exact mem_bot
  obtain ⟨S,hS,hSm⟩ := he
  obtain ⟨_,hs,⟨i,rfl⟩⟩ := mem_closure_iff_nhds.mp hp S hS
  exact hSm (show i ∈ m ⁻¹' S from hs)

/-- Continuity of the orbit inverse in the compact-open coefficient
topology. The domain is an arbitrary topological space. -/
theorem orbit_inverse_continuousAt (A : HolAction P n Y) (h : Kahler Ω)
    {X : Type*} [TopologicalSpace X] (p : X → G ⧸ A.stabilizer Ω) (x : X)
    (H : ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ v w,
      ContinuousAt (fun r : X × Coord n => formOrbit A Ω (p r.1) c r.2 v w) (x,z)) :
    ContinuousAt p x := by
  intro U hU
  change p ⁻¹' U ∈ 𝓝 x
  by_contra hn
  let F := (p ⁻¹' U)ᶜ
  have hx : x ∈ closure F := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    by_contra he
    apply hn
    apply mem_of_superset hV
    intro y hy
    by_contra hy'
    exact he ⟨y,hy,hy'⟩
  let g := fun i : ↥F => rep (p i.val)
  let f := fun i => A.back (g i)
  let r : ↥F → (Y → Y) × (Y → Y) := fun i => ((f i).e,(f i).e.symm)
  obtain ⟨l,⟨b,c⟩,hl,ha,hbc⟩ := compact_extract hx r
  have hb (y : Y) : Tendsto (fun i => (f i).e y) l (𝓝 (b y)) :=
    tendsto_pi_nhds.mp ((continuous_fst.tendsto (b,c)).comp hbc) y
  have hc (y : Y) : Tendsto (fun i => (f i).e.symm y) l (𝓝 (c y)) :=
    tendsto_pi_nhds.mp ((continuous_snd.tendsto (b,c)).comp hbc) y
  have ht : Converges l (fun i => A.orbit Ω (g i)) (A.orbit Ω (rep (p x))) := by
    intro d z hz
    apply bilinear_limit
    intro v w
    let iota := fun r : ↥F × Coord n => (r.1.val,r.2)
    have hi : Tendsto iota (l ×ˢ 𝓝 z) (𝓝 (x,z)) := by
      have hl₁ : Tendsto (@Prod.fst ↥F (Coord n)) (l ×ˢ 𝓝 z) l := tendsto_fst
      have hl₂ : Tendsto (@Prod.snd ↥F (Coord n)) (l ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
      exact (ha.comp hl₁).prodMk_nhds hl₂
    have hvw := (H d z hz v w).tendsto.comp hi
    simpa only [Function.comp_def,iota,g,formOrbit] using hvw
  obtain ⟨u,hu,hu'⟩ := pull_limit A h g (rep (p x)) ht b c hb hc
  rw [project_rep] at hu'
  have hq : Tendsto (fun i => project (A.stabilizer Ω) (g i)) l (𝓝 (p x)) := by
    rw [← hu']
    exact QuotientGroup.continuous_mk.continuousAt.tendsto.comp hu
  obtain ⟨i,hi⟩ := (show ∀ᶠ i in l, project (A.stabilizer Ω) (g i) ∈ U from hq hU).exists
  rw [show project (A.stabilizer Ω) (g i) = p i.val from project_rep _] at hi
  exact i.property hi

end MetricLimits

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [ConnectedSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]
    {P : LieChart G E} {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    [IsManifold 𝓘(ℂ, Coord n) ∞ Y] [ConnectedSpace Y] {Ω : Forms n Y}
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Smooth plots of the orbit are exactly jointly smooth families of
metrics lying in the orbit. Neither continuity in the quotient nor a
choice of local representatives is assumed. -/
theorem plotAt_iff_joint (A : HolAction P n Y) (h : Kahler Ω)
    (R : P.RealForm (A.stabilizer Ω)) (p : D → G ⧸ A.stabilizer Ω) (x : D) :
    P.PlotAt p x ↔ ∀ (c : Patch n Y) z, z ∈ c.dom → ∀ u v,
      ContDiffAt ℝ ∞ (fun w : D × Coord n => formOrbit A Ω (p w.1) c w.2 u v) (x,z) := by
  constructor
  · intro hp c z hz u v
    obtain ⟨s,hs,he⟩ := hp
    let a := s x
    let α := fun y => a⁻¹ * s y
    let Ψ := fun w : D × Coord n => (P.e (α w.1),w.2)
    let d := move (A.back a) c
    have hΨ : ContDiffAt ℝ ∞ Ψ (x,z) :=
      (hs.2.comp (x,z) contDiffAt_fst).prodMk contDiffAt_snd
    have hT : ContDiffAt ℝ ∞
        (fun w : E × Coord n => A.orbit Ω (P.e.symm w.1) d w.2 u v) (Ψ (x,z)) := by
      simp only [Ψ,α,a,inv_mul_cancel,P.centre]
      exact A.coefficient_smooth h d z hz u v
    apply (hT.comp _ hΨ).congr_of_eventuallyEq
    have hα : ContinuousAt α x := continuousAt_const.mul hs.1
    have h0 : α x ∈ P.e.source := by
      simpa only [a,α,inv_mul_cancel] using P.one_mem
    have hfst : Tendsto Prod.fst (𝓝 (x,z)) (𝓝 x) := continuousAt_fst
    filter_upwards [hfst.eventually he,
      hfst.eventually (show ∀ᶠ y in 𝓝 x, α y ∈ P.e.source from
        hα (P.e.open_source.mem_nhds h0))] with w hw hw'
    simp only [Function.comp_apply,Ψ,hw,P.e.left_inv hw',formOrbit_project]
    have hm : A.orbit Ω (s w.1) = pull (A.back a) (A.orbit Ω (α w.1)) := by
      rw [← A.orbit_mul,show a * α w.1 = s w.1 by simp [α]]
    rw [hm]
    rfl
  · intro H
    have hc := MetricLimits.orbit_inverse_continuousAt A h p x
      (fun c z hz u v => (H c z hz u v).continuousAt)
    apply plotAt_of_coefficients A h R hc
    intro c z u v
    by_cases hz : z ∈ c.dom
    · have hp : ContDiffAt ℝ ∞ (fun y : D => (y,z)) x :=
        contDiffAt_id.prodMk contDiffAt_const
      exact (H c z hz u v).comp x hp
    · have he : (fun y => (formOrbit A Ω ∘ p) y c z u v) = (fun _ : D => (0 : ℝ)) := by
        funext y
        change Ω (move (A.back (rep (p y))) c) z u v = 0
        rw [(h.1 (move (A.back (rep (p y))) c)).2.1 z hz]
        rfl
      rw [he]
      exact contDiffAt_const

end ComplexFiberBundle.Geometry.Mabuchi.OrbitCharts
end
