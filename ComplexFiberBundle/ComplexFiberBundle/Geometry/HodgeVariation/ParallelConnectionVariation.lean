import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
import ComplexFiberBundle.Geometry.GaugeTheory.HolonomyDetectsGaugeExactness
import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Li–Sheng, proof of Proposition 6.25, and CTW25, Lemma 5.12.

A flat principal bundle is presented by its parallel transport functor.
The coordinates in the individual principal torsors need no regularity.
Smooth frames are obtained by transporting a single initial frame along
local branches of the marked path cover. This gives one smooth structure
for the adjoint sections, the forms and the infinitesimal connection.

We prove the holonomy criterion intrinsically in these frames, allowing
complex Lie groups without a chosen matrix realization.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent

namespace ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation

section MixedDerivatives

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem timeLine (z : ℂ) :
    HasDerivAt (fun t : ℝ => (t,z)) ((1 : ℝ),(0 : ℂ)) 0 := by
  have hc : HasFDerivAt (fun _ : ℝ => z) (0 : ℝ →L[ℝ] ℂ) 0 := hasFDerivAt_const ..
  exact ((ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.prodMk hc).hasDerivAt

private theorem timeRate {f : ℝ × ℂ → W} {z : ℂ}
    (h : DifferentiableAt ℝ f (0,z)) :
    HasDerivAt (fun t => f (t,z)) (fderiv ℝ f (0,z) (1,0)) 0 :=
  h.hasFDerivAt.comp_hasDerivAt 0 (timeLine z)

def timeVelocity (f : ℝ × ℂ → W) (z : ℂ) : W :=
  deriv (fun t => f (t,z)) 0

private theorem timeVelocity_eq {f : ℝ × ℂ → W}
    (h : ∀ z, ContDiffAt ℝ ∞ f (0,z)) :
    timeVelocity f = fun z => fderiv ℝ f (0,z) (1,0) := by
  funext z
  exact (timeRate ((h z).differentiableAt (by simp))).deriv

theorem timeSmooth {f : ℝ × ℂ → W}
    (h : ∀ z, ContDiffAt ℝ ∞ f (0,z)) : ContDiff ℝ ∞ (timeVelocity f) := by
  rw [timeVelocity_eq h]
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) (0,z) :=
    (h z).fderiv_right (by simp)
  have hc : ContDiffAt ℝ ∞ (fun y : ℂ => fderiv ℝ f (0,y)) z :=
    hd.comp z (ContinuousLinearMap.inr ℝ ℝ ℂ).contDiff.contDiffAt
  exact hc.clm_apply contDiffAt_const

/-- Exchange differentiation in the deformation parameter and in the
surface direction. The evaluation point z is held fixed in the first
argument of the relative parallel transport. -/
private theorem mixed {f : ℝ × ℂ → W} (z v : ℂ)
    (h : ∀ w, ContDiffAt ℝ ∞ f (0,w))
    (ht : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (t,z)) :
    HasDerivAt (fun t => fderiv ℝ (fun w => f (t,w)) z v)
      (fderiv ℝ (timeVelocity f) z v) 0 := by
  let g := fderiv ℝ f
  let e : ℝ × ℂ := (1,0)
  let d : ℝ × ℂ := (0,v)
  have hg : ContDiffAt ℝ ∞ g (0,z) := (h z).fderiv_right (by simp)
  have dg := hg.differentiableAt (by simp)
  have h₁ : HasDerivAt (fun t => g (t,z) d)
      (fderiv ℝ g (0,z) e d) 0 := by
    simpa only [map_zero, zero_add, add_zero] using
      (timeRate dg).clm_apply (hasDerivAt_const (0 : ℝ) d)
  let ev : ((ℝ × ℂ) →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W e
  let inc : ℂ →L[ℝ] ℝ × ℂ := ContinuousLinearMap.inr ℝ ℝ ℂ
  have h₂ : HasFDerivAt (fun y : ℂ => g (0,y) e)
      (ev.comp ((fderiv ℝ g (0,z)).comp inc)) z :=
    ev.hasFDerivAt.comp z (dg.hasFDerivAt.comp z inc.hasFDerivAt)
  have he : timeVelocity f = fun y => g (0,y) e := timeVelocity_eq h
  rw [he, h₂.fderiv]
  change HasDerivAt _ (fderiv ℝ g (0,z) d e) 0
  have hs : fderiv ℝ g (0,z) d e = fderiv ℝ g (0,z) e d :=
    (h z).isSymmSndFDerivAt (by simp) d e
  rw [hs]
  refine h₁.congr_of_eventuallyEq ?_
  filter_upwards [ht] with t hdt
  have hinc : HasFDerivAt (fun w : ℂ => (t,w)) inc z := by
    have hc : HasFDerivAt (fun _ : ℂ => t) (0 : ℂ →L[ℝ] ℝ) z := hasFDerivAt_const ..
    exact hc.prodMk (ContinuousLinearMap.id ℝ ℂ).hasFDerivAt
  exact congrArg (fun L : ℂ →L[ℝ] W => L v) (hdt.hasFDerivAt.comp z hinc).fderiv

end MixedDerivatives

/-- A choice of one point in each principal torsor gives these group
coordinates for transport. The composition order is the order of left
multiplication on the chosen right G-torsors. -/
structure Transport (X : Type*) [TopologicalSpace X] (G : Type*) [Group G] where
  go : ∀ {x y : X}, Path x y → G
  stationary : ∀ x : X, go (Path.refl x) = 1
  reverse : ∀ {x y : X} (γ : Path x y), go γ.symm = (go γ)⁻¹
  concat : ∀ {x y z : X} (γ : Path x y) (δ : Path y z),
    go (γ.trans δ) = go δ * go γ
  homotopy : ∀ {x y : X} (γ δ : Path x y), γ.Homotopic δ → go γ = go δ

/-- A smooth surface atlas and local sections of the path cover.
Each branch extends by parallel transport inside its chart. -/
structure ParallelCover (X : Type*) [TopologicalSpace X] (p : X) (ι : Type*) where
  chart : ι → OpenPartialHomeomorph X ℂ
  full : ∀ i, (chart i).target = Set.univ
  cover : ∀ x : X, ∃ i, x ∈ (chart i).source
  smooth_change : ∀ i j (z : ℂ), (chart i).symm z ∈ (chart j).source →
    ContDiffAt ℝ ∞ (fun w => chart j ((chart i).symm w)) z
  branch : ∀ (_i : ι) (x : X), Path p x
  extension : ∀ i {x y : X} (γ : Path x y),
    (∀ r, γ r ∈ (chart i).source) → ((branch i x).trans γ).Homotopic (branch i y)
  locally_constant : ∀ i j (x : X), x ∈ (chart i).source → x ∈ (chart j).source →
    ∀ᶠ y in 𝓝 x, ((branch j y).trans (branch i y).symm).Homotopic
      ((branch j x).trans (branch i x).symm)

universe uX uI

variable {X : Type uX} [TopologicalSpace X] {p : X} {ι : Type uI}
  {G : Type*} [Group G]

namespace ParallelCover

variable (A : ParallelCover X p ι)

def point (i : ι) (z : ℂ) : X := (A.chart i).symm z

def cross (i j : ι) (z : ℂ) : ℂ := A.chart j (A.point i z)

def turn (i j : ι) (z : ℂ) : Path p p :=
  (A.branch j (A.point i z)).trans (A.branch i (A.point i z)).symm

theorem cross_point (i j : ι) (z : ℂ) (h : A.point i z ∈ (A.chart j).source) :
    A.point j (A.cross i j z) = A.point i z := (A.chart j).left_inv h

end ParallelCover

def monodromy (p : X) (F : ℝ → Transport X G) (t : ℝ) (γ : Path p p) : G :=
  (F t).go γ

/-- Coordinates in the moving parallel frame of a vector expressed in
its fixed central parallel frame. -/
def toParallel (A : ParallelCover X p ι) (F : ℝ → Transport X G)
    (i : ι) (z : ℂ) (t : ℝ) : G :=
  ((F t).go (A.branch i (A.point i z)))⁻¹ * (F 0).go (A.branch i (A.point i z))

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace V G]
  [LieGroup 𝓘(ℂ,V) ∞ G]

def motionChart (A : ParallelCover X p ι) (F : ℝ → Transport X G)
    (i : ι) (q : ℝ × ℂ) : V :=
  chartAt V (1 : G) (toParallel A F i q.2 q.1)

def relativeChart (A : ParallelCover X p ι) (F : ℝ → Transport X G)
    (i : ι) (z : ℂ) (q : ℝ × ℂ) : V :=
  chartAt V (1 : G) ((toParallel A F i z q.1)⁻¹ * toParallel A F i q.2 q.1)

/-- Smooth parameter dependence of the parallel trivializations and
of the relative transports. Only germs at the central parameter and
the spatial diagonal are needed. -/
structure SmoothTransport (A : ParallelCover X p ι) (F : ℝ → Transport X G) : Prop where
  motion_cont : ∀ i z, ContinuousAt (toParallel A F i z) 0
  motion_smooth : ∀ i z, ContDiffAt ℝ ∞ (motionChart V A F i) (0,z)
  relative_smooth : ∀ i z w, ContDiffAt ℝ ∞ (relativeChart V A F i z) (0,w)
  diagonal : ∀ i z, ∀ᶠ t in 𝓝 (0 : ℝ),
    DifferentiableAt ℝ (relativeChart V A F i z) (t,z)
  loop_cont : ∀ γ : Path p p,
    ContinuousAt (fun t => (F t).go γ * ((F 0).go γ)⁻¹) 0
  loop_diff : ∀ γ : Path p p, DifferentiableAt ℝ
    (fun t => chartAt V (1 : G) ((F t).go γ * ((F 0).go γ)⁻¹)) 0

/-- In the fixed marked frame the connection is the left logarithmic
spatial derivative of the change to parallel coordinates. -/
def connection (A : ParallelCover X p ι) (F : ℝ → Transport X G)
    (t : ℝ) (i : ι) (z : ℂ) : ℂ →L[ℝ] V :=
  fderiv ℝ (fun w => relativeChart V A F i z (t,w)) z

def potential (A : ParallelCover X p ι) (F : ℝ → Transport X G)
    (i : ι) : ℂ → V := timeVelocity (motionChart V A F i)

/-- Smooth sections of the adjoint bundle of the central transport.
Its transition maps are the differentials of principal conjugation. -/
structure AdSection (A : ParallelCover X p ι) (D : Transport X G) where
  coeff : ι → ℂ → V
  smooth : ∀ i, ContDiff ℝ ∞ (coeff i)
  glue : ∀ i j z, A.point i z ∈ (A.chart j).source →
    coeff i z = adjoint V (D.go (A.turn i j z)) (coeff j (A.cross i j z))

structure AdForm (A : ParallelCover X p ι) (D : Transport X G) where
  coeff : ι → ℂ → (ℂ →L[ℝ] V)
  smooth : ∀ i, ContDiff ℝ ∞ (coeff i)
  glue : ∀ i j z, A.point i z ∈ (A.chart j).source → ∀ v,
    coeff i z v = adjoint V (D.go (A.turn i j z))
      (coeff j (A.cross i j z) (fderiv ℝ (A.cross i j) z v))

def zeroForm (A : ParallelCover X p ι) (D : Transport X G) : AdForm V A D where
  coeff := fun _ _ => 0
  smooth := fun _ => contDiff_const
  glue := by intro i j z h v; simp

variable {V} {A : ParallelCover X p ι} {F : ℝ → Transport X G} {D : Transport X G}

/-- The connection differential on the adjoint bundle is ordinary
spatial differentiation in these parallel frames. -/
def gaugeRelation (a b : AdForm V A D) : Prop :=
  ∃ s : AdSection V A D, ∀ i z,
    a.coeff i z = b.coeff i z + fderiv ℝ (s.coeff i) z

def flatClass (a : AdForm V A D) : Quot (gaugeRelation (V := V) (A := A) (D := D)) :=
  Quot.mk _ a

theorem class_zero_of_primitive (a : AdForm V A D) (s : AdSection V A D)
    (h : ∀ i z, a.coeff i z = fderiv ℝ (s.coeff i) z) :
    flatClass a = flatClass (zeroForm V A D) := by
  have hr : gaugeRelation a (zeroForm V A D) := by
    refine ⟨s, ?_⟩
    intro i z
    rw [h]
    exact (zero_add _).symm
  exact Quot.sound hr

theorem potential_smooth (h : SmoothTransport V A F) (i : ι) :
    ContDiff ℝ ∞ (potential V A F i) := timeSmooth (h.motion_smooth i)

private theorem motion_rate (h : SmoothTransport V A F) (i : ι) (z : ℂ) :
    AtUnit (toParallel A F i z) (potential V A F i z) := by
  refine ⟨by simp [toParallel], h.motion_cont i z, ?_⟩
  exact (timeRate ((h.motion_smooth i z).differentiableAt (by simp))).differentiableAt.hasDerivAt

theorem loop_rate (h : SmoothTransport V A F) (γ : Path p p) :
    AtUnit (fun t => (F t).go γ * ((F 0).go γ)⁻¹)
      (rightVelocity V (monodromy p F) γ) :=
  ⟨mul_inv_cancel _, h.loop_cont γ, (h.loop_diff γ).hasDerivAt⟩

/-- The local infinitesimal connection is the differential of the
velocity of the parallel frame. This differentiates the actual relative
transport before identifying the resulting local primitive. -/
theorem connection_rate (h : SmoothTransport V A F) (i : ι) (z v : ℂ) :
    HasDerivAt (fun t => connection V A F t i z v)
      (fderiv ℝ (potential V A F i) z v) 0 := by
  let f := relativeChart V A F i z
  have he (w : ℂ) : timeVelocity f w = potential V A F i w - potential V A F i z := by
    have hw : AtUnit (fun t => (toParallel A F i z t)⁻¹ * toParallel A F i w t)
        (timeVelocity f w) := by
      refine ⟨by simp [toParallel], (h.motion_cont i z).inv.mul (h.motion_cont i w), ?_⟩
      exact (timeRate ((h.relative_smooth i z w).differentiableAt
        (by simp))).differentiableAt.hasDerivAt
    have hp := (motion_rate h i z).times hw
    have hc : (fun t => toParallel A F i z t *
        ((toParallel A F i z t)⁻¹ * toParallel A F i w t)) = toParallel A F i w := by
      funext t
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    rw [hc] at hp
    rw [eq_sub_iff_add_eq, add_comm]
    exact hp.rate.unique (motion_rate h i w).rate
  have hd := mixed (f := f) z v (h.relative_smooth i z) (h.diagonal i z)
  have du := ((potential_smooth h i).differentiable (by simp) z).hasFDerivAt
  rw [funext he, (du.sub_const (potential V A F i z)).fderiv] at hd
  exact hd

private theorem transition_identity (a b c d : G) :
    (a⁻¹ * b * (c⁻¹ * d)⁻¹) * ((c⁻¹ * d) * (b⁻¹ * d) * (c⁻¹ * d)⁻¹) =
      a⁻¹ * c := by
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]

/-- The defect of the local primitives on an overlap is the right
logarithmic derivative of the corresponding marked loop. -/
theorem potential_transition (h : SmoothTransport V A F) (i j : ι) (z : ℂ)
    (hj : A.point i z ∈ (A.chart j).source) :
    potential V A F i z = rightVelocity V (monodromy p F) (A.turn i j z) +
      adjoint V ((F 0).go (A.turn i j z)) (potential V A F j (A.cross i j z)) := by
  let γ := A.turn i j z
  let g := (F 0).go γ
  have he : (fun t => ((F t).go γ * g⁻¹) *
      (g * toParallel A F j (A.cross i j z) t * g⁻¹)) = toParallel A F i z := by
    funext t
    dsimp only [g, γ, ParallelCover.turn, toParallel]
    rw [A.cross_point i j z hj]
    simp only [Transport.concat, Transport.reverse]
    exact transition_identity _ _ _ _
  have hp := (loop_rate h γ).times ((motion_rate h j (A.cross i j z)).conjugated g)
  rw [he] at hp
  exact (motion_rate h i z).rate.unique hp.rate

/-- The single base-frame velocity corrects all local primitives at
once. The resulting smooth global adjoint section is independent of
the choice of branch used to transport the initial frame. -/
theorem primitive_of_horizontal (h : SmoothTransport V A F)
    (hb : characterVelocity V (monodromy p F) =
      characterVelocity V (fun _ : ℝ => monodromy p F 0)) :
    ∃ s : AdSection V A (F 0), ∀ i z,
      fderiv ℝ (potential V A F i) z = fderiv ℝ (s.coeff i) z := by
  obtain ⟨u, hu⟩ := inner_of_horizontal V (monodromy p F) hb
  let s : AdSection V A (F 0) :=
    { coeff := fun i z => potential V A F i z + u
      smooth := fun i => (potential_smooth h i).add contDiff_const
      glue := by
        intro i j z hj
        have hr : rightVelocity V (monodromy p F) (A.turn i j z) =
            adjoint V ((F 0).go (A.turn i j z)) u - u := hu _
        rw [potential_transition h i j z hj, hr, map_add]
        abel }
  refine ⟨s, ?_⟩
  intro i z
  have hd := ((potential_smooth h i).differentiable (by simp) z).hasFDerivAt
  exact (hd.add_const u).fderiv.symm

open MeasureTheory
open scoped Interval

set_option maxHeartbeats 2400000

/-! The marked Betti differential on polygonal loops, following
Li–Sheng, lines 2686–2691. -/

def basedLoops (p : X) (D : Transport X G) (γ : Path p p) : G := D.go γ

def characterRelation (p : X) (G : Type*) [Group G] : Setoid (Transport X G) where
  r B C := ∃ a : G, ∀ γ : Path p p, C.go γ = a⁻¹ * B.go γ * a
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro B
      exact ⟨1, fun γ => by simp⟩
    · rintro B C ⟨a,ha⟩
      refine ⟨a⁻¹, fun γ => ?_⟩
      rw [ha γ, inv_inv]
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
    · rintro B C E ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨a * b, fun γ => ?_⟩
      rw [hb γ, ha γ, mul_inv_rev]
      simp only [mul_assoc]

def markedCharacter (p : X) (D : Transport X G) :=
  Quotient.mk (characterRelation p G) D

variable (V)

abbrev CharacterSpace (p : X) (D : Transport X G) :=
  (Path p p → V) ⧸ LinearMap.range (frameDifferential V (basedLoops p D))

/-- Infinitesimal representations of the marked fundamental group,
modulo the differential of a common change of initial frame. We use
right velocities, with the order of composition of `Transport`. -/
abbrev CharacterTangent (p : X) (D : Transport X G) :=
  {b : CharacterSpace V p D // ∃ r : Path p p → V,
    (∀ γ δ : Path p p, γ.Homotopic δ → r γ = r δ) ∧
    (∀ γ δ : Path p p, r (γ.trans δ) = r δ + adjoint V (D.go δ) (r γ)) ∧
    (LinearMap.range (frameDifferential V (basedLoops p D))).mkQ r = b}

def constantTangent (p : X) (D : Transport X G) : CharacterTangent V p D := by
  refine ⟨0, (0 : Path p p → V), ?_, ?_, ?_⟩
  · intro γ δ h
    rfl
  · intro γ δ
    simp only [Pi.zero_apply, map_zero, add_zero]
  · exact map_zero _

variable {V}

private theorem product_rate {a b : ℝ → G} {u v : V}
    (ha : AtUnit (fun t => a t * (a 0)⁻¹) u)
    (hb : AtUnit (fun t => b t * (b 0)⁻¹) v) :
    AtUnit (fun t => b t * a t * (b 0 * a 0)⁻¹)
      (v + adjoint V (b 0) u) := by
  have d := hb.times (ha.conjugated (b 0))
  have e : (fun t => b t * (b 0)⁻¹ * (b 0 * (a t * (a 0)⁻¹) * (b 0)⁻¹)) =
      fun t => b t * a t * (b 0 * a 0)⁻¹ := by
    funext t
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [e] at d
  exact d

def pathTangent (h : SmoothTransport V A F) : CharacterTangent V p (F 0) := by
  refine ⟨characterVelocity V (monodromy p F), rightVelocity V (monodromy p F),
    ?_, ?_, rfl⟩
  · intro γ δ hγδ
    have e : (fun t => chartAt V (1 : G) ((F t).go γ * ((F 0).go γ)⁻¹)) =
        fun t => chartAt V (1 : G) ((F t).go δ * ((F 0).go δ)⁻¹) := by
      funext t
      rw [(F t).homotopy _ _ hγδ, (F 0).homotopy _ _ hγδ]
    exact congrArg (fun f : ℝ → V => deriv f 0) e
  · intro γ δ
    have d := product_rate (a := fun t => (F t).go γ)
      (b := fun t => (F t).go δ) (loop_rate h γ) (loop_rate h δ)
    change deriv (fun t => chartAt V (1 : G)
      ((F t).go (γ.trans δ) * ((F 0).go (γ.trans δ))⁻¹)) 0 = _
    simp only [Transport.concat]
    exact d.rate.deriv

/-- The second coordinate of the derivative of an arbitrary curve in
a marked character leaf. Open-path transports can vary. -/
theorem pathTangent_of_constant [ConnectedSpace G] [FiniteDimensional ℝ V]
    (h : SmoothTransport V A F) {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ))
    (smooth : ∀ γ : Path p p, ∀ t ∈ U,
      ContinuousAt (fun r => (F r).go γ) t ∧
      ContDiffAt ℝ ∞ (fun r => chartAt V ((F t).go γ) ((F r).go γ)) t)
    (fixed : ∀ t ∈ U, markedCharacter p (F t) = markedCharacter p (F 0)) :
    pathTangent h = constantTangent V p (F 0) := by
  apply Subtype.ext
  refine fixed_character V (monodromy p F) hU smooth ?_
  intro t ht
  have e : (characterRelation p G).r (F 0) (F t) :=
    Quotient.exact (fixed t ht).symm
  exact e

/-- A segment is specified by its two endpoints in one parallel chart.
Its marked homotopy class uses the two parallel branches. -/
inductive MarkedWalk (A : ParallelCover X p ι) : X → X → Type (max uX uI) where
  | stay (x : X) : MarkedWalk A x x
  | edge (i : ι) (z w : ℂ) : MarkedWalk A (A.point i z) (A.point i w)
  | cat {x y z : X} (c : MarkedWalk A x y) (d : MarkedWalk A y z) : MarkedWalk A x z

namespace MarkedWalk

def path : {x y : X} → MarkedWalk A x y → Path x y
  | _, _, .stay x => Path.refl x
  | _, _, .edge i z w => (A.branch i (A.point i z)).symm.trans (A.branch i (A.point i w))
  | _, _, .cat c d => (path c).trans (path d)

/-- Agreement with transport along any arc contained in the chart. -/
theorem edge_transport (D : Transport X G) (i : ι) (z w : ℂ)
    (γ : Path (A.point i z) (A.point i w))
    (hγ : ∀ t, γ t ∈ (A.chart i).source) :
    D.go (path (edge (A := A) i z w)) = D.go γ := by
  have h := D.homotopy _ _ (A.extension i γ hγ)
  rw [D.concat] at h
  rw [path, D.concat, D.reverse, ← h, mul_assoc, mul_inv_cancel, mul_one]

private theorem in_chart (A : ParallelCover X p ι) (i : ι) (x y : X)
    (hx : x ∈ (A.chart i).source) (hy : y ∈ (A.chart i).source) :
    Nonempty (MarkedWalk A x y) := by
  have ex : A.point i (A.chart i x) = x := (A.chart i).left_inv hx
  have ey : A.point i (A.chart i y) = y := (A.chart i).left_inv hy
  have c := edge (A := A) i (A.chart i x) (A.chart i y)
  rw [ex, ey] at c
  exact ⟨c⟩

theorem connects [ConnectedSpace X] (A : ParallelCover X p ι) (x y : X) :
    Nonempty (MarkedWalk A x y) := by
  classical
  let U : Set X := {z | Nonempty (MarkedWalk A x z)}
  have ho : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro z hz
    obtain ⟨i,hi⟩ := A.cover z
    obtain ⟨c⟩ : Nonempty (MarkedWalk A x z) := hz
    refine Filter.mem_of_superset ((A.chart i).open_source.mem_nhds hi) ?_
    intro w hw
    obtain ⟨d⟩ := in_chart A i z w hi hw
    exact ⟨.cat c d⟩
  have hc : IsOpen Uᶜ := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro z hz
    obtain ⟨i,hi⟩ := A.cover z
    refine Filter.mem_of_superset ((A.chart i).open_source.mem_nhds hi) ?_
    intro w hw hwu
    obtain ⟨c⟩ : Nonempty (MarkedWalk A x w) := hwu
    obtain ⟨d⟩ := in_chart A i w z hw hi
    exact hz ⟨.cat c d⟩
  by_contra hy
  have hpc : IsPreconnected (Set.univ : Set X) := isPreconnected_univ
  have hcov : (Set.univ : Set X) ⊆ U ∪ Uᶜ := by
    intro z _
    by_cases hz : z ∈ U
    · exact Or.inl hz
    · exact Or.inr hz
  obtain ⟨z,_,hz,hn⟩ := hpc U Uᶜ ho hc hcov
    ⟨x, Set.mem_univ _, ⟨.stay x⟩⟩ ⟨y, Set.mem_univ _, hy⟩
  exact hn hz

end MarkedWalk

variable (V)

def sampleLoops (A : ParallelCover X p ι) :
    (Path p p → V) →ₗ[ℝ] (MarkedWalk A p p → V) where
  toFun r c := r c.path
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def testedOrbit (A : ParallelCover X p ι) (D : Transport X G) :
    V →ₗ[ℝ] (MarkedWalk A p p → V) :=
  (sampleLoops V A).comp (frameDifferential V (basedLoops p D))

abbrev CharacterReadings (A : ParallelCover X p ι) (D : Transport X G) :=
  (MarkedWalk A p p → V) ⧸ LinearMap.range (testedOrbit V A D)

/-- Restrict the actual character tangent to marked polygonal loops.
One frame change is used on the entire collection of loops. -/
def evaluateCharacter (A : ParallelCover X p ι) (D : Transport X G) :
    CharacterSpace V p D →ₗ[ℝ] CharacterReadings V A D :=
  (LinearMap.range (frameDifferential V (basedLoops p D))).liftQ
    ((LinearMap.range (testedOrbit V A D)).mkQ.comp (sampleLoops V A)) (by
      intro r hr
      obtain ⟨u,hu⟩ := hr
      rw [← hu]
      change (LinearMap.range (testedOrbit V A D)).mkQ (testedOrbit V A D u) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨u,rfl⟩)

variable {V}

def increment (a : AdForm V A D) (i : ι) (z w : ℂ) : V :=
  ∫ t in (0 : ℝ)..1, a.coeff i (z + t • (w - z)) (w - z)

/-- Right logarithmic transport differential. In a parallel frame the
linearized transport equation on a segment is u' = -a(γ'). -/
def walkRate (a : AdForm V A D) : {x y : X} → MarkedWalk A x y → V
  | _, _, .stay _ => 0
  | _, _, .edge i z w =>
      -(adjoint V (D.go (A.branch i (A.point i w))) (increment a i z w))
  | _, _, .cat c d => walkRate a d + adjoint V (D.go d.path) (walkRate a c)

def holonomyDifferential (a : AdForm V A D) : CharacterReadings V A D :=
  (LinearMap.range (testedOrbit V A D)).mkQ (fun c => walkRate a c)

private theorem integrate_gradient [FiniteDimensional ℝ V]
    (f : ℂ → V) (hf : ContDiff ℝ ∞ f) (z w : ℂ) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ f (z + t • (w - z)) (w - z)) = f w - f z := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let l : ℝ → ℂ := fun t => z + t • (w - z)
  have dl (t : ℝ) : HasDerivAt l (w - z) t := by
    have d := (hasDerivAt_const t z).add ((hasDerivAt_id' t).smul_const (w - z))
    simp only [zero_add, one_smul] at d
    exact d
  have df (t : ℝ) : HasDerivAt (f ∘ l) (fderiv ℝ f (l t) (w - z)) t :=
    ((hf.differentiable (by simp) (l t)).hasFDerivAt).comp_hasDerivAt t (dl t)
  have cl : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have cf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have ci : Continuous (fun t => fderiv ℝ f (l t) (w - z)) :=
    (cf.continuous.comp cl).clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => df t) (ci.intervalIntegrable 0 1)
  have h₀ : l 0 = z := by simp [l]
  have h₁ : l 1 = w := by
    change z + (1 : ℝ) • (w - z) = w
    rw [one_smul, add_comm, sub_add_cancel]
  simp only [Function.comp_apply, h₀, h₁] at h
  exact h

/-- Comparison of the integral formula with the actual derivative of
parallel transport. This works on arbitrary moving flat families. -/
private theorem walk_rate [FiniteDimensional ℝ V]
    (h : SmoothTransport V A F) (a : AdForm V A (F 0))
    (ha : ∀ i, a.coeff i = fderiv ℝ (potential V A F i))
    {x y : X} (c : MarkedWalk A x y) :
    AtUnit (fun t => (F t).go c.path * ((F 0).go c.path)⁻¹) (walkRate a c) := by
  induction c with
  | stay x =>
    simp only [MarkedWalk.path, walkRate, Transport.stationary, inv_one, mul_one]
    exact ⟨rfl, continuousAt_const, hasDerivAt_const (0 : ℝ) _⟩
  | edge i z w =>
    let g := (F 0).go (A.branch i (A.point i w))
    have hd := ((motion_rate h i w).inverted.times (motion_rate h i z)).conjugated g
    have hi : increment a i z w = potential V A F i w - potential V A F i z := by
      unfold increment
      rw [ha i]
      exact integrate_gradient _ (potential_smooth h i) z w
    have he : (fun t => (F t).go (MarkedWalk.path (.edge (A := A) i z w)) *
        ((F 0).go (MarkedWalk.path (.edge (A := A) i z w)))⁻¹) =
        fun t => g * ((toParallel A F i w t)⁻¹ * toParallel A F i z t) * g⁻¹ := by
      funext t
      simp only [g, MarkedWalk.path, Transport.concat, Transport.reverse, toParallel,
        mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
    rw [he, walkRate, hi, ← map_neg, neg_sub, sub_eq_add_neg, add_comm]
    exact hd
  | cat c d hc hd =>
    simp only [MarkedWalk.path, walkRate, Transport.concat]
    exact product_rate (a := fun t => (F t).go c.path)
      (b := fun t => (F t).go d.path) hc hd

theorem holonomyDifferential_curve [FiniteDimensional ℝ V]
    (h : SmoothTransport V A F) (a : AdForm V A (F 0))
    (ha : ∀ i, a.coeff i = fderiv ℝ (potential V A F i)) :
    holonomyDifferential a = evaluateCharacter V A (F 0) (pathTangent h).val := by
  have he : (fun c : MarkedWalk A p p => walkRate a c) =
      sampleLoops V A (rightVelocity V (monodromy p F)) := by
    funext c
    exact (walk_rate h a ha c).rate.deriv.symm
  exact congrArg (LinearMap.range (testedOrbit V A (F 0))).mkQ he

private theorem increment_add [FiniteDimensional ℝ V]
    (a b : AdForm V A D) (s : AdSection V A D)
    (h : ∀ i z, b.coeff i z = a.coeff i z + fderiv ℝ (s.coeff i) z)
    (i : ι) (z w : ℂ) :
    increment b i z w = increment a i z w + (s.coeff i w - s.coeff i z) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let l : ℝ → ℂ := fun t => z + t • (w - z)
  have cl : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have ca : Continuous (fun t => a.coeff i (l t) (w - z)) :=
    ((a.smooth i).continuous.comp cl).clm_apply continuous_const
  have ds : ContDiff ℝ ∞ (fderiv ℝ (s.coeff i)) :=
    (s.smooth i).fderiv_right (by simp)
  have cs : Continuous (fun t => fderiv ℝ (s.coeff i) (l t) (w - z)) :=
    (ds.continuous.comp cl).clm_apply continuous_const
  unfold increment
  simp only [h, ContinuousLinearMap.add_apply]
  rw [intervalIntegral.integral_add (ca.intervalIntegrable 0 1) (cs.intervalIntegrable 0 1),
    integrate_gradient _ (s.smooth i) z w]

/-- Gauge invariance of the character differential, proved before
passing to the quotient of the joint tangent tensors. -/
theorem holonomyDifferential_gauge [FiniteDimensional ℝ V]
    (a b : AdForm V A D) (s : AdSection V A D)
    (h : ∀ i z, b.coeff i z = a.coeff i z + fderiv ℝ (s.coeff i) z) :
    holonomyDifferential b = holonomyDifferential a := by
  classical
  let k (x : X) := Classical.choose (A.cover x)
  have hk (x : X) : x ∈ (A.chart (k x)).source := Classical.choose_spec (A.cover x)
  let u (x : X) := adjoint V (D.go (A.branch (k x) x))
    (s.coeff (k x) (A.chart (k x) x))
  have hu (i : ι) (z : ℂ) : u (A.point i z) =
      adjoint V (D.go (A.branch i (A.point i z))) (s.coeff i z) := by
    dsimp only [u]
    rw [s.glue i (k (A.point i z)) z (hk _), ParallelCover.turn,
      D.concat, D.reverse, ← adjoint_product, mul_inv_cancel_left, ParallelCover.cross]
  have hr {x y : X} (c : MarkedWalk A x y) :
      walkRate b c = walkRate a c + (adjoint V (D.go c.path) (u x) - u y) := by
    induction c with
    | stay x =>
      simp only [walkRate, MarkedWalk.path, Transport.stationary, adjoint_one_apply,
        sub_self, add_zero]
    | edge i z w =>
      simp only [walkRate, MarkedWalk.path, Transport.concat, Transport.reverse,
        increment_add a b s h, hu, ← adjoint_product, mul_assoc, inv_mul_cancel,
        mul_one, map_add, map_sub]
      abel
    | cat c d hc hd =>
      simp only [walkRate, MarkedWalk.path, Transport.concat, hc, hd,
        adjoint_product, map_add, map_sub]
      abel
  apply sub_eq_zero.mp
  unfold holonomyDifferential
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨u p, ?_⟩
  funext c
  change frameDifferential V (basedLoops p D) (u p) c.path = walkRate b c - walkRate a c
  rw [frameDifferential_apply, hr, add_sub_cancel_left, basedLoops]

/-- The segment estimate in HolonomyDetectsGaugeExactness, with a
vector-space codomain. This removes the need for a matrix embedding
of the Lie group in the exactness argument. -/
private theorem radial_derivative [FiniteDimensional ℝ V] (f : ℂ → V)
    (B : ℂ → (ℂ →L[ℝ] V)) (hc : Continuous B) (z : ℂ)
    (h : ∀ d : ℂ, f (z + d) - f z = ∫ t in (0 : ℝ)..1, B (z + t • d) d) :
    HasFDerivAt f (B z) z := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hw : Tendsto B (𝓝 z) (𝓝 (B z)) := hc.continuousAt
  have hpre : B ⁻¹' Metric.ball (B z) ε ∈ 𝓝 z :=
    hw (Metric.ball_mem_nhds (B z) hε)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hpre
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with d hd
  have hd' : ‖d‖ < δ := by simpa [Metric.mem_ball] using hd
  have cp : Continuous (fun t : ℝ => z + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ca : Continuous (fun t : ℝ => B (z + t • d) d) :=
    (hc.comp cp).clm_apply continuous_const
  have cb : Continuous (fun _ : ℝ => B z d) := continuous_const
  have ia : IntervalIntegrable (fun t : ℝ => B (z + t • d) d) volume 0 1 :=
    ca.intervalIntegrable 0 1
  have ib : IntervalIntegrable (fun _ : ℝ => B z d) volume 0 1 :=
    cb.intervalIntegrable 0 1
  have ci : (∫ _t in (0 : ℝ)..1, B z d) = B z d := by
    simp [intervalIntegral.integral_const]
  change ‖f (z + d) - f z - B z d‖ ≤ ε * ‖d‖
  calc
    _ = ‖∫ t in (0 : ℝ)..1, (B (z + t • d) d - B z d)‖ := by
      rw [intervalIntegral.integral_sub ia ib, ci, h d]
    _ ≤ ε * ‖d‖ * |(1 : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by
        first
        | exact ht
        | exact ⟨ht.1.le, ht.2⟩
        | rw [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
          exact ⟨ht.1.le, ht.2⟩
        | rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
          exact ht
      have small : z + t • d ∈ Metric.ball z δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg ht'.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg d) ht'.2) hd'
      have b : dist (B (z + t • d)) (B z) < ε := hsub small
      rw [dist_eq_norm] at b
      change ‖(B (z + t • d) - B z) d‖ ≤ ε * ‖d‖
      exact ((B (z + t • d) - B z).le_opNorm d).trans
        (mul_le_mul_of_nonneg_right b.le (norm_nonneg d))
    _ = ε * ‖d‖ := by simp

def carry (a : AdForm V A D) {x y : X} (c : MarkedWalk A x y) (v : V) : V :=
  adjoint V (D.go c.path) v - walkRate a c

private theorem carry_cat (a : AdForm V A D) {x y z : X}
    (c : MarkedWalk A x y) (d : MarkedWalk A y z) (v : V) :
    carry a (.cat c d) v = carry a d (carry a c v) := by
  simp only [carry, MarkedWalk.path, walkRate, Transport.concat, adjoint_product, map_sub]
  abel

private theorem carry_inj (a : AdForm V A D) {x y : X} (c : MarkedWalk A x y) :
    Function.Injective (carry a c) := by
  intro u v h
  have he := congrArg (fun w => w + walkRate a c) h
  simp only [carry, sub_add_cancel] at he
  have hk := congrArg (adjoint V (D.go c.path)⁻¹) he
  simpa only [← adjoint_product, inv_mul_cancel, adjoint_one_apply] using hk

private theorem carry_edge (a : AdForm V A D) (i : ι) (z w : ℂ) (u : V) :
    carry a (.edge i z w) u = adjoint V (D.go (A.branch i (A.point i w)))
      (adjoint V (D.go (A.branch i (A.point i z)))⁻¹ u + increment a i z w) := by
  simp only [carry, MarkedWalk.path, walkRate, Transport.concat, Transport.reverse,
    adjoint_product, sub_neg_eq_add, map_add]

/-- Infinitesimal holonomy detection for an arbitrary smooth adjoint
form on the marked bundle. The input is the differential on based
loops. No local or global primitive is supplied. -/
theorem primitive_of_stationary [ConnectedSpace X] [FiniteDimensional ℝ V]
    (a : AdForm V A D) (h : holonomyDifferential a = 0) :
    ∃ s : AdSection V A D, ∀ i z, a.coeff i z = fderiv ℝ (s.coeff i) z := by
  classical
  rw [holonomyDifferential, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨v,hv⟩ := h
  have fixes (c : MarkedWalk A p p) : carry a c v = v := by
    have e : frameDifferential V (basedLoops p D) v c.path = walkRate a c := congrFun hv c
    rw [frameDifferential_apply] at e
    change adjoint V (D.go c.path) v - v = walkRate a c at e
    unfold carry
    rw [← e]
    abel
  let go (x : X) := Classical.choice (MarkedWalk.connects A p x)
  let back (x : X) := Classical.choice (MarkedWalk.connects A x p)
  let u (x : X) := carry a (go x) v
  have endpoint {x : X} (c : MarkedWalk A p x) : carry a c v = u x := by
    apply carry_inj a (back x)
    exact ((carry_cat a c (back x) v).symm.trans (fixes _)).trans
      (((carry_cat a (go x) (back x) v).symm.trans (fixes _)).symm)
  let f (i : ι) (z : ℂ) :=
    adjoint V (D.go (A.branch i (A.point i z)))⁻¹ (u (A.point i z))
  have step (i : ι) (z w : ℂ) : f i w = f i z + increment a i z w := by
    let e : MarkedWalk A (A.point i z) (A.point i w) := .edge i z w
    have hu : carry a e (u (A.point i z)) = u (A.point i w) :=
      (carry_cat a (go (A.point i z)) e v).symm.trans (endpoint _)
    change adjoint V (D.go (A.branch i (A.point i w)))⁻¹ (u (A.point i w)) = _
    rw [← hu]
    dsimp only [e]
    rw [carry_edge, ← adjoint_product, inv_mul_cancel, adjoint_one_apply]
  have df (i : ι) (z : ℂ) : HasFDerivAt (f i) (a.coeff i z) z := by
    refine radial_derivative (f i) (a.coeff i) (a.smooth i).continuous z ?_
    intro d
    rw [step i z (z + d), add_sub_cancel_left]
    unfold increment
    rw [add_sub_cancel_left]
  have hf (i : ι) : ContDiff ℝ ∞ (f i) := by
    refine contDiff_infty_iff_fderiv.mpr ⟨fun z => (df i z).differentiableAt, ?_⟩
    have de : fderiv ℝ (f i) = a.coeff i := funext fun z => (df i z).fderiv
    rw [de]
    exact a.smooth i
  refine ⟨{ coeff := f, smooth := hf, glue := ?_ }, fun i z => (df i z).fderiv.symm⟩
  intro i j z hj
  dsimp only [f, ParallelCover.turn]
  rw [A.cross_point i j z hj, D.concat, D.reverse, ← adjoint_product,
    mul_assoc, mul_inv_cancel, mul_one]

end ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation

end