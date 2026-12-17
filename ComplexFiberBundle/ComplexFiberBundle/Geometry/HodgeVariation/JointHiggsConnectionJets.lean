import ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
Li–Sheng, arXiv:2602.13838v3, Proposition 6.25 near line 2761,
citing CTW25, Lemma 5.12. The horizontal velocity in the marked real
product of lines 2686–2691 is (ν,0). We differentiate the full Higgs
form and the reduction, and compute the principal Lie derivative in
parallel frames. This gives the primitive u + D(Y) after a change of
representative. The calculation applies to every harmonic splitting.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation

namespace ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass

variable {X : Type*} [TopologicalSpace X] {p : X} {ι : Type*}
  {A : ParallelCover X p ι}

abbrev EndFields (ι : Type*) := ι → ℂ → (ℂ →L[ℝ] ℂ)

/-- Complex structures on the fixed smooth marked surface, expressed
in its real surface charts. -/
structure SurfaceStructure (A : ParallelCover X p ι) where
  value : EndFields ι
  smooth : ∀ i, ContDiff ℝ ∞ (value i)
  square : ∀ i z v, value i z (value i z v) = -v
  glue : ∀ i j z, A.point i z ∈ (A.chart j).source → ∀ v,
    fderiv ℝ (A.cross i j) z (value i z v) =
      value j (A.cross i j z) (fderiv ℝ (A.cross i j) z v)

structure MarkingField (A : ParallelCover X p ι) where
  value : ι → ℂ → ℂ
  smooth : ∀ i, ContDiff ℝ ∞ (value i)
  glue : ∀ i j z, A.point i z ∈ (A.chart j).source →
    fderiv ℝ (A.cross i j) z (value i z) = value j (A.cross i j z)

/-- The infinitesimal action of changing the marking on a complex
structure is its tensor Lie derivative. -/
def lieStructure (J : SurfaceStructure A) (Y : MarkingField A) : EndFields ι :=
  fun i z => fderiv ℝ (J.value i) z (Y.value i z) +
    (J.value i z).comp (fderiv ℝ (Y.value i) z) -
    (fderiv ℝ (Y.value i) z).comp (J.value i z)

def markingDirections (J : SurfaceStructure A) : Submodule ℝ (EndFields ι) :=
  Submodule.span ℝ (Set.range (lieStructure J))

/-- Ambient quotient for the real Teichmüller velocities. The actual
velocities below are derivatives of smooth complex structures. -/
abbrev BaseClass (J : SurfaceStructure A) := EndFields ι ⧸ markingDirections J

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]

def complexScale (c : ℂ) : V →L[ℝ] V :=
  (c • ContinuousLinearMap.id ℂ V).restrictScalars ℝ

/-- Smooth Higgs fields and reduction in the central parallel frames.
The associated connection is A + (Φ - Φ*)/(2i), with moving adjoint. -/
structure HiggsCurve (A : ParallelCover X p ι) (F : ℝ → Transport X G) where
  regular : SmoothTransport V A F
  surface : ℝ → SurfaceStructure A
  chern : ℝ → AdForm V A (F 0)
  phi : ℝ → AdForm V A (F 0)
  dagger : ℝ → ι → ℂ → (V →L[ℝ] V)
  dagger_smooth : ∀ t i, ContDiff ℝ ∞ (dagger t i)
  dagger_square : ∀ t i z x, dagger t i z (dagger t i z x) = x
  dagger_I : ∀ t i z x, dagger t i z (Complex.I • x) =
    -Complex.I • dagger t i z x
  dagger_glue : ∀ t i j z, A.point i z ∈ (A.chart j).source → ∀ x,
    dagger t i z (adjoint V ((F 0).go (A.turn i j z)) x) =
      adjoint V ((F 0).go (A.turn i j z)) (dagger t j (A.cross i j z) x)
  surface_diff : ∀ i z, DifferentiableAt ℝ (fun t => (surface t).value i z) 0
  chern_diff : ∀ i z, DifferentiableAt ℝ (fun t => (chern t).coeff i z) 0
  phi_diff : ∀ i z, DifferentiableAt ℝ (fun t => (phi t).coeff i z) 0
  dagger_diff : ∀ i z, DifferentiableAt ℝ (fun t => dagger t i z) 0
  type10 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i z v,
    (phi t).coeff i z ((surface t).value i z v) = Complex.I • (phi t).coeff i z v
  associated : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i z v,
    connection V A F t i z v = (chern t).coeff i z v +
      (2 * Complex.I)⁻¹ • ((phi t).coeff i z v - dagger t i z ((phi t).coeff i z v))

structure JointComponents where
  nu : ℂ →L[ℝ] ℂ
  beta : ℂ →L[ℝ] V
  psi : ℂ →L[ℝ] V

variable {V} {F : ℝ → Transport X G}

private theorem scaleDerivative (c : ℂ) {f : ℝ → V} {w : V}
    (h : HasDerivAt f w (0 : ℝ)) :
    HasDerivAt (fun t => c • f t) (c • w) (0 : ℝ) :=
  (complexScale V c).hasFDerivAt.comp_hasDerivAt 0 h

private theorem evalDerivative {q : ℝ → (ℂ →L[ℝ] V)}
    (hq : DifferentiableAt ℝ q 0) (v : ℂ) :
    HasDerivAt (fun t => q t v) (deriv q 0 v) 0 := by
  simpa using hq.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) v)

private theorem fieldDerivative (c v : ℂ)
    (q : ℝ → (ℂ →L[ℝ] V)) (j : ℝ → (ℂ →L[ℝ] ℂ))
    (hq : DifferentiableAt ℝ q 0) (hj : DifferentiableAt ℝ j 0) :
    deriv (fun t => c • q t v - q t (j t v)) 0 =
      c • deriv q 0 v - deriv q 0 (j 0 v) - q 0 (deriv j 0 v) := by
  have dv := evalDerivative hq v
  have dj : HasDerivAt (fun t => j t v) (deriv j 0 v) 0 := by
    simpa using hj.hasDerivAt.clm_apply (hasDerivAt_const (0 : ℝ) v)
  have dh : HasDerivAt (fun t => q t (j t v))
      (deriv q 0 (j 0 v) + q 0 (deriv j 0 v)) 0 := by
    simpa only [add_comm] using hq.hasDerivAt.clm_apply dj
  have hd : HasDerivAt (fun t => c • q t v - q t (j t v))
      (c • deriv q 0 v - (deriv q 0 (j 0 v) + q 0 (deriv j 0 v))) 0 :=
    HasDerivAt.sub (scaleDerivative c dv) dh
  rw [hd.deriv]
  abel

namespace HiggsCurve

variable (C : HiggsCurve V A F)

/-- The components (ν,β,ψ) in the central Chern splitting. The last
component is the (1,0) projection of the moving Higgs derivative. -/
def components (i : ι) (z : ℂ) : JointComponents V :=
  let j := (C.surface 0).value i z
  let a := deriv (fun t => (C.chern t).coeff i z) 0
  let r := deriv (fun t => (C.phi t).coeff i z) 0
  { nu := deriv (fun t => (C.surface t).value i z) 0
    beta := (complexScale V Complex.I).comp a - a.comp j
    psi := (complexScale V (2 * Complex.I)⁻¹).comp
      ((complexScale V Complex.I).comp r + r.comp j) }

/-- Include the moving (0,1) part Φν/(2i). -/
def fullHiggsVelocity (i : ι) (z : ℂ) : ℂ →L[ℝ] V :=
  (C.components i z).psi + (complexScale V (2 * Complex.I)⁻¹).comp
    (((C.phi 0).coeff i z).comp (C.components i z).nu)

/-- The moving-type calculation in the actual parallel frames, which
need not be holomorphic frames for the Higgs holomorphic structure. -/
theorem fullHiggsVelocity_eq (i : ι) (z v : ℂ) :
    C.fullHiggsVelocity i z v = deriv (fun t => (C.phi t).coeff i z) 0 v := by
  let q : ℝ → (ℂ →L[ℝ] V) := fun t => (C.phi t).coeff i z
  let j : ℝ → (ℂ →L[ℝ] ℂ) := fun t => (C.surface t).value i z
  let r := deriv q 0
  have hz : HasDerivAt (fun t => Complex.I • q t v - q t (j t v)) (0 : V) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq ?_
    filter_upwards [C.type10] with t ht
    exact sub_eq_zero.mpr (ht i z v).symm
  have he := hz.deriv
  rw [fieldDerivative Complex.I v q j (C.phi_diff i z) (C.surface_diff i z)] at he
  have h : q 0 (deriv j 0 v) = Complex.I • r v - r (j 0 v) :=
    (sub_eq_zero.mp he).symm
  change (2 * Complex.I)⁻¹ • (Complex.I • r v + r (j 0 v)) +
    (2 * Complex.I)⁻¹ • q 0 (deriv j 0 v) = r v
  rw [h, ← smul_add]
  have e : Complex.I • r v + r (j 0 v) + (Complex.I • r v - r (j 0 v)) =
      (2 * Complex.I) • r v := by
    rw [mul_smul, two_smul ℂ]
    abel
  rw [e, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]

/-- The full first variation in the fixed smooth bundle, including
the derivative of the adjoint involution of the moving reduction. -/
def firstCoeff (i : ι) (z : ℂ) : ℂ →L[ℝ] V :=
  let r := C.fullHiggsVelocity i z
  let q := (C.phi 0).coeff i z
  let a := deriv (fun t => (C.chern t).coeff i z) 0
  let P := C.dagger 0 i z
  let dP := deriv (fun t => C.dagger t i z) 0
  a + (complexScale V (2 * Complex.I)⁻¹).comp (r - (dP.comp q + P.comp r))

def expression (i : ι) (z v : ℂ) (t : ℝ) : V :=
  (C.chern t).coeff i z v + (2 * Complex.I)⁻¹ •
    ((C.phi t).coeff i z v - C.dagger t i z ((C.phi t).coeff i z v))

theorem expression_derivative (i : ι) (z v : ℂ) :
    HasDerivAt (C.expression i z v) (C.firstCoeff i z v) 0 := by
  have da := evalDerivative (C.chern_diff i z) v
  have df : HasDerivAt (fun t => (C.phi t).coeff i z v)
      (C.fullHiggsVelocity i z v) 0 := by
    rw [C.fullHiggsVelocity_eq]
    exact evalDerivative (C.phi_diff i z) v
  have ds : HasDerivAt (fun t => C.dagger t i z ((C.phi t).coeff i z v))
      (deriv (fun t => C.dagger t i z) 0 ((C.phi 0).coeff i z v) +
        C.dagger 0 i z (C.fullHiggsVelocity i z v)) 0 := by
    simpa only [add_comm] using (C.dagger_diff i z).hasDerivAt.clm_apply df
  exact HasDerivAt.add da (scaleDerivative (2 * Complex.I)⁻¹ (HasDerivAt.sub df ds))

theorem connection_derivative (i : ι) (z v : ℂ) :
    HasDerivAt (fun t => connection V A F t i z v) (C.firstCoeff i z v) 0 := by
  refine (C.expression_derivative i z v).congr_of_eventuallyEq ?_
  filter_upwards [C.associated] with t ht
  exact ht i z v

/-- Identify the field computation with the independently differentiated
parallel transport of the associated connection. -/
theorem firstCoeff_eq (i : ι) :
    C.firstCoeff i = fderiv ℝ (potential V A F i) := by
  funext z
  apply ContinuousLinearMap.ext
  intro v
  exact (C.connection_derivative i z v).unique (connection_rate C.regular i z v)

private theorem expression_glue (i j : ι) (z : ℂ)
    (hj : A.point i z ∈ (A.chart j).source) (v : ℂ) (t : ℝ) :
    C.expression i z v t = adjoint V ((F 0).go (A.turn i j z))
      (C.expression j (A.cross i j z) (fderiv ℝ (A.cross i j) z v) t) := by
  unfold expression
  rw [(C.chern t).glue i j z hj v, (C.phi t).glue i j z hj v,
    C.dagger_glue t i j z hj]
  simp only [map_add, map_sub, map_smul]

/-- The actual first variation is a smooth adjoint one-form. Smoothness
comes from the local parallel potentials. Its transition law follows
also directly from the global Chern, Higgs and reduction data. -/
def aTr : AdForm V A (F 0) where
  coeff := C.firstCoeff
  smooth := by
    intro i
    rw [C.firstCoeff_eq i]
    exact (potential_smooth C.regular i).fderiv_right (by simp)
  glue := by
    intro i j z hj v
    let g := (F 0).go (A.turn i j z)
    let L := (adjoint V g).restrictScalars ℝ
    have hd := L.hasFDerivAt.comp_hasDerivAt 0
      (C.expression_derivative j (A.cross i j z) (fderiv ℝ (A.cross i j) z v))
    refine (C.expression_derivative i z v).unique ?_
    exact hd.congr_of_eventuallyEq (Eventually.of_forall (C.expression_glue i j z hj v))

end HiggsCurve

section
variable (V) (G)

/-- The infinitesimal adjoint representation in the identity chart. -/
def infinitesimalAd : V →L[ℝ] (V →L[ℂ] V) :=
  fderiv ℝ (fun x : V => adjoint V ((chartAt V (1 : G)).symm x))
    (chartAt V (1 : G) 1)

/-- Compact real form described by its group conjugation. -/
structure CompactForm where
  sigma : G ≃* G
  involutive : Function.Involutive sigma
  compact : IsCompact {g : G | sigma g = g}
  regular : ∀ g : G, ContinuousAt sigma g ∧
    ContDiffAt ℝ ∞ (fun x : V => chartAt V (sigma g)
      (sigma ((chartAt V g).symm x))) (chartAt V g g)

end

def CompactForm.differential (K : CompactForm V G) : V →L[ℝ] V :=
  fderiv ℝ (fun x : V => chartAt V (1 : G)
    (K.sigma ((chartAt V (1 : G)).symm x))) (chartAt V (1 : G) 1)

section
variable (V)

abbrev Triple (ι : Type*) := ι → ℂ → JointComponents V

def frameLog (k : ℂ → G) (z : ℂ) : ℂ →L[ℝ] V :=
  fderiv ℝ (fun w => chartAt V (1 : G) (k w * (k z)⁻¹)) z

/-- A compact reduction in parallel frames. The Chern coefficient is
the compact projection of D, given by −(dk k⁻¹ + (dk k⁻¹)*)/2. -/
structure ReducedSurface (A : ParallelCover X p ι) (D : Transport X G)
    (K : CompactForm V G) where
  surface : SurfaceStructure A
  frame : ι → ℂ → G
  frame_smooth : ∀ i z, ContinuousAt (frame i) z ∧
    ContDiffAt ℝ ∞ (fun w => chartAt V (frame i z) (frame i w)) z
  overlap : ∀ i j z, A.point i z ∈ (A.chart j).source →
    K.sigma ((frame i z)⁻¹ * D.go (A.turn i j z) * frame j (A.cross i j z)) =
      (frame i z)⁻¹ * D.go (A.turn i j z) * frame j (A.cross i j z)
  dagger : ι → ℂ → (V →L[ℝ] V)
  dagger_frame : ∀ i z x, dagger i z x =
    -(adjoint V (frame i z) (K.differential (adjoint V (frame i z)⁻¹ x)))
  dagger_smooth : ∀ i, ContDiff ℝ ∞ (dagger i)
  dagger_square : ∀ i z x, dagger i z (dagger i z x) = x
  dagger_I : ∀ i z x, dagger i z (Complex.I • x) = -Complex.I • dagger i z x
  dagger_glue : ∀ i j z, A.point i z ∈ (A.chart j).source → ∀ x,
    dagger i z (adjoint V (D.go (A.turn i j z)) x) =
      adjoint V (D.go (A.turn i j z)) (dagger j (A.cross i j z) x)
  chern : AdForm V A D
  projection : ∀ i z v, chern.coeff i z v =
    -((2 : ℝ)⁻¹ • (frameLog V (frame i) z v + dagger i z (frameLog V (frame i) z v)))

/-- In the splitting by D an invariant principal vector field consists
of its base vector field and the equivariant function D(Y). -/
structure AutomorphismField (A : ParallelCover X p ι) (D : Transport X G) where
  base : MarkingField A
  vertical : AdSection V A D

end

variable {D : Transport X G} {K : CompactForm V G}

section
variable (G)

def bracketWedge (a b : ℂ → V) (v w : ℂ) : V :=
  infinitesimalAd V G (a v) (b w) - infinitesimalAd V G (a w) (b v)

def covariantExterior (a b : ℂ → (ℂ →L[ℝ] V)) (z v w : ℂ) : V :=
  fderiv ℝ b z v w - fderiv ℝ b z w v + bracketWedge G (a z) (b z) v w

end

namespace ReducedSurface

variable (R : ReducedSurface V A D K)

theorem chern_self (i : ι) (z v : ℂ) :
    R.dagger i z (R.chern.coeff i z v) = R.chern.coeff i z v := by
  rw [R.projection i z v]
  simp only [map_neg, map_smul, map_add, R.dagger_square, add_comm]

/-- In a parallel frame the self-adjoint part Ψ of D is −A. Recover
Φ from Ψ by Φ(v) = i Ψ(v) + Ψ(jv). -/
def phi : AdForm V A D where
  coeff := fun i z => -((complexScale V Complex.I).comp (R.chern.coeff i z) +
    (R.chern.coeff i z).comp (R.surface.value i z))
  smooth := by
    intro i
    have h : ContDiff ℝ ∞ (fun _ : ℂ => complexScale V Complex.I) := contDiff_const
    exact ((h.clm_comp (R.chern.smooth i)).add
      ((R.chern.smooth i).clm_comp (R.surface.smooth i))).neg
  glue := by
    intro i j z hj v
    change -(Complex.I • R.chern.coeff i z v +
      R.chern.coeff i z (R.surface.value i z v)) =
      adjoint V (D.go (A.turn i j z))
        (-(Complex.I • R.chern.coeff j (A.cross i j z) (fderiv ℝ (A.cross i j) z v) +
          R.chern.coeff j (A.cross i j z)
            (R.surface.value j (A.cross i j z) (fderiv ℝ (A.cross i j) z v))))
    rw [R.chern.glue i j z hj v, R.chern.glue i j z hj (R.surface.value i z v),
      R.surface.glue i j z hj v]
    simp only [map_neg, map_add, map_smul]

theorem phi_apply (i : ι) (z v : ℂ) :
    R.phi.coeff i z v = -(Complex.I • R.chern.coeff i z v +
      R.chern.coeff i z (R.surface.value i z v)) := rfl

theorem type10 (i : ι) (z v : ℂ) :
    R.phi.coeff i z (R.surface.value i z v) = Complex.I • R.phi.coeff i z v := by
  simp only [R.phi_apply, R.surface.square, map_neg, smul_neg, smul_add,
    smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- Recombining the projected connection and the Higgs form recovers
exactly D, whose coefficient in the reference frame is zero. -/
theorem recombine (i : ι) (z v : ℂ) :
    R.chern.coeff i z v + (2 * Complex.I)⁻¹ •
      (R.phi.coeff i z v - R.dagger i z (R.phi.coeff i z v)) = 0 := by
  have he : R.phi.coeff i z v - R.dagger i z (R.phi.coeff i z v) =
      -((2 * Complex.I) • R.chern.coeff i z v) := by
    simp only [R.phi_apply, map_neg, map_add, R.dagger_I, R.chern_self, neg_smul]
    rw [mul_smul, two_smul ℂ]
    abel
  rw [he, smul_neg, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero),
    one_smul, add_neg_cancel]

/-- The two Hitchin equations in parallel coordinates. On a complex
curve the covariant exterior derivative of a (1,0)-form is its dbar. -/
def hitchinEquations (B Q : AdForm V A D) (P : ι → ℂ → (V →L[ℝ] V)) : Prop :=
  ∀ i z v w,
    let a := B.coeff i
    let q := Q.coeff i
    let θ : ℂ → V := fun x => (2 * Complex.I)⁻¹ • q z x
    covariantExterior G a q z v w = 0 ∧
    fderiv ℝ a z v w - fderiv ℝ a z w v +
      infinitesimalAd V G (a z v) (a z w) +
      bracketWedge G θ (fun x => P i z (θ x)) v w = 0

def Harmonic : Prop :=
  hitchinEquations R.chern R.phi R.dagger

/-- The types and the two semiharmonic equations of lines 2672–2678.
The contraction is included in D' on the moving (0,1) component. -/
def Semiharmonic (T : Triple V ι) : Prop :=
  (∀ i, ContDiff ℝ ∞ (fun z => (T i z).nu) ∧
    ContDiff ℝ ∞ (fun z => (T i z).beta) ∧
    ContDiff ℝ ∞ (fun z => (T i z).psi)) ∧
  (∀ i z v,
    (T i z).nu (R.surface.value i z v) = -R.surface.value i z ((T i z).nu v) ∧
    (T i z).beta (R.surface.value i z v) = -Complex.I • (T i z).beta v ∧
    (T i z).psi (R.surface.value i z v) = Complex.I • (T i z).psi v) ∧
  ∀ i z v w,
    let a := R.chern.coeff i
    let θ : ℂ → V := fun x => (2 * Complex.I)⁻¹ • R.phi.coeff i z x
    let b := fun x => (T i x).beta
    let q := fun x => (T i x).psi
    let h := fun x => (complexScale V (2 * Complex.I)⁻¹).comp
      ((R.phi.coeff i x).comp (T i x).nu)
    covariantExterior G a q z v w + bracketWedge G θ (b z) v w +
      covariantExterior G a h z v w = 0 ∧
    covariantExterior G a b z v w +
      bracketWedge G (fun x => R.dagger i z (θ x)) (q z) v w = 0

end ReducedSurface

private theorem centerConnection (i : ι) (z v : ℂ) :
    connection V A F 0 i z v = 0 := by
  have he : (fun w => relativeChart V A F i z (0,w)) =
      fun _ : ℂ => chartAt V (1 : G) 1 := by
    funext w
    simp [relativeChart, toParallel]
  have hd : HasFDerivAt (fun _ : ℂ => chartAt V (1 : G) 1)
      (0 : ℂ →L[ℝ] V) z := hasFDerivAt_const ..
  unfold connection
  rw [he]
  exact congrArg (fun L : ℂ →L[ℝ] V => L v) hd.fderiv

private theorem constantSmooth : SmoothTransport V A (fun _ : ℝ => D) := by
  have hm (i : ι) : motionChart V A (fun _ : ℝ => D) i =
      fun _ : ℝ × ℂ => chartAt V (1 : G) 1 := by
    funext q
    simp only [motionChart, toParallel, inv_mul_cancel]
  have hr (i : ι) (z : ℂ) : relativeChart V A (fun _ : ℝ => D) i z =
      fun _ : ℝ × ℂ => chartAt V (1 : G) 1 := by
    funext q
    simp only [relativeChart, toParallel, inv_mul_cancel, inv_one, one_mul]
  constructor
  · intro i z
    exact continuousAt_const
  · intro i z
    rw [hm i]
    exact contDiffAt_const
  · intro i z w
    rw [hr i z]
    exact contDiffAt_const
  · intro i z
    rw [hr i z]
    have h : ContDiff ℝ ∞ (fun _ : ℝ × ℂ => chartAt V (1 : G) 1) := contDiff_const
    exact Eventually.of_forall fun t => h.differentiable (by simp) (t,z)
  · intro γ
    exact continuousAt_const
  · intro γ
    exact (hasDerivAt_const (0 : ℝ)
      (chartAt V (1 : G) (D.go γ * (D.go γ)⁻¹))).differentiableAt

/-- The constant central germ provides the coefficients at which the
infinitesimal automorphism action is evaluated. Its velocity is zero. -/
def ReducedSurface.centerCurve (R : ReducedSurface V A D K) :
    HiggsCurve V A (fun _ : ℝ => D) where
  regular := constantSmooth
  surface := fun _ => R.surface
  chern := fun _ => R.chern
  phi := fun _ => R.phi
  dagger := fun _ => R.dagger
  dagger_smooth := fun _ => R.dagger_smooth
  dagger_square := fun _ => R.dagger_square
  dagger_I := fun _ => R.dagger_I
  dagger_glue := fun _ => R.dagger_glue
  surface_diff := fun i z =>
    (hasDerivAt_const (0 : ℝ) (R.surface.value i z)).differentiableAt
  chern_diff := fun i z =>
    (hasDerivAt_const (0 : ℝ) (R.chern.coeff i z)).differentiableAt
  phi_diff := fun i z =>
    (hasDerivAt_const (0 : ℝ) (R.phi.coeff i z)).differentiableAt
  dagger_diff := fun i z =>
    (hasDerivAt_const (0 : ℝ) (R.dagger i z)).differentiableAt
  type10 := Eventually.of_forall fun _ => R.type10
  associated := by
    refine Eventually.of_forall fun t i z v => ?_
    exact (centerConnection (V := V) (A := A) (F := fun _ : ℝ => D) i z v).trans
      (R.recombine i z v).symm

namespace AutomorphismField

variable (Y Z : AutomorphismField V A D)

def dx (i : ι) (z : ℂ) := fderiv ℝ (Y.base.value i) z

def du (i : ι) (z : ℂ) := fderiv ℝ (Y.vertical.coeff i) z

/-- Tensor Lie derivative in a parallel principal frame. -/
def lie (i : ι) (a : ℂ → (ℂ →L[ℝ] V)) (z v : ℂ) : V :=
  fderiv ℝ a z (Y.base.value i z) v + a z (Y.dx i z v) -
    infinitesimalAd V G (Y.vertical.coeff i z) (a z v)

/-- Evaluate Y(ω(H)) − ω([Y,H]) on the constant horizontal coordinate
vector H = (v,0). The bracket has components (−dX(v),−du(v)). The
vertical derivative of the equivariant coefficient is −ad(u). -/
def principalLie (i : ι) (a : ℂ → (ℂ →L[ℝ] V)) (z v : ℂ) : V :=
  (fderiv ℝ a z (Y.base.value i z) v -
    infinitesimalAd V G (Y.vertical.coeff i z) (a z v)) -
    (a z (-Y.dx i z v) + -Y.du i z v)

theorem principalLie_eq (i : ι) (a : ℂ → (ℂ →L[ℝ] V)) (z v : ℂ) :
    Y.principalLie i a z v = Y.lie i a z v + Y.du i z v := by
  unfold principalLie lie
  rw [map_neg]
  abel

def minus : AutomorphismField V A D where
  base :=
    { value := fun i z => Y.base.value i z - Z.base.value i z
      smooth := fun i => (Y.base.smooth i).sub (Z.base.smooth i)
      glue := by
        intro i j z h
        rw [map_sub, Y.base.glue i j z h, Z.base.glue i j z h] }
  vertical :=
    { coeff := fun i z => Y.vertical.coeff i z - Z.vertical.coeff i z
      smooth := fun i => (Y.vertical.smooth i).sub (Z.vertical.smooth i)
      glue := by
        intro i j z h
        rw [Y.vertical.glue i j z h, Z.vertical.glue i j z h, map_sub] }

theorem base_minus (i : ι) (z : ℂ) :
    (Y.minus Z).base.value i z = Y.base.value i z - Z.base.value i z := rfl

theorem vertical_minus (i : ι) (z : ℂ) :
    (Y.minus Z).vertical.coeff i z = Y.vertical.coeff i z - Z.vertical.coeff i z := rfl

theorem dx_minus (i : ι) (z : ℂ) :
    (Y.minus Z).dx i z = Y.dx i z - Z.dx i z :=
  (((Y.base.smooth i).differentiable (by simp) z).hasFDerivAt.sub
    ((Z.base.smooth i).differentiable (by simp) z).hasFDerivAt).fderiv

theorem du_minus (i : ι) (z : ℂ) :
    (Y.minus Z).du i z = Y.du i z - Z.du i z :=
  (((Y.vertical.smooth i).differentiable (by simp) z).hasFDerivAt.sub
    ((Z.vertical.smooth i).differentiable (by simp) z).hasFDerivAt).fderiv

theorem lie_minus (i : ι) (a : ℂ → (ℂ →L[ℝ] V)) (z v : ℂ) :
    (Y.minus Z).lie i a z v = Y.lie i a z v - Z.lie i a z v := by
  simp only [lie, base_minus, vertical_minus, dx_minus, map_sub,
    ContinuousLinearMap.sub_apply]
  abel

end AutomorphismField

/-- The vertical coefficient of the principal complex structure in a
fixed smooth frame. -/
def verticalPart (j : ℂ → (ℂ →L[ℝ] ℂ)) (a : ℂ → (ℂ →L[ℝ] V))
    (z : ℂ) : ℂ →L[ℝ] V :=
  (complexScale V Complex.I).comp (a z) - (a z).comp (j z)

theorem verticalPart_apply (j : ℂ → (ℂ →L[ℝ] ℂ)) (a : ℂ → (ℂ →L[ℝ] V))
    (z v : ℂ) : verticalPart j a z v = Complex.I • a z v - a z (j z v) := rfl

def baseVelocity (j : SurfaceStructure A) (T : Triple V ι) : BaseClass j :=
  (markingDirections j).mkQ (fun i z => (T i z).nu)

namespace HiggsCurve

variable (C : HiggsCurve V A F)
  (Y Z : AutomorphismField V A (F 0))

def principalJ (i : ι) (z : ℂ) (w : ℂ × V) : ℂ × V :=
  ((C.surface 0).value i z w.1, Complex.I • w.2 +
    verticalPart ((C.surface 0).value i) ((C.chern 0).coeff i) z w.1)

theorem principalJ_square (i : ι) (z v : ℂ) (u : V) :
    C.principalJ i z (C.principalJ i z (v,u)) = (-v,-u) := by
  refine Prod.ext ((C.surface 0).square i z v) ?_
  change Complex.I • (Complex.I • u +
    verticalPart ((C.surface 0).value i) ((C.chern 0).coeff i) z v) +
    verticalPart ((C.surface 0).value i) ((C.chern 0).coeff i) z
      ((C.surface 0).value i z v) = -u
  simp only [verticalPart_apply, (C.surface 0).square, map_neg, smul_add,
    smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

def nuOrbit (i : ι) (z v : ℂ) : ℂ :=
  fderiv ℝ ((C.surface 0).value i) z (Y.base.value i z) v +
    (C.surface 0).value i z (Y.dx i z v) - Y.dx i z ((C.surface 0).value i z v)

/-- Lie derivative of the vertical coefficient of J, converted back
to the central Chern splitting. The two terms in du come from the
vertical component of the bracket with a horizontal coordinate vector. -/
def betaOrbit (i : ι) (z v : ℂ) : V :=
  Y.lie i (verticalPart ((C.surface 0).value i) ((C.chern 0).coeff i)) z v +
    Complex.I • Y.du i z v - Y.du i z ((C.surface 0).value i z v) +
    (C.chern 0).coeff i z (C.nuOrbit Y i z v)

def psiOrbit (i : ι) (z v : ℂ) : V :=
  (2 * Complex.I)⁻¹ • (Complex.I • Y.lie i ((C.phi 0).coeff i) z v +
    Y.lie i ((C.phi 0).coeff i) z ((C.surface 0).value i z v))

theorem nuOrbit_sub (i : ι) (z v : ℂ) :
    C.nuOrbit (Y.minus Z) i z v = C.nuOrbit Y i z v - C.nuOrbit Z i z v := by
  simp only [nuOrbit, AutomorphismField.base_minus, AutomorphismField.dx_minus,
    map_sub, ContinuousLinearMap.sub_apply]
  abel

theorem betaOrbit_sub (i : ι) (z v : ℂ) :
    C.betaOrbit (Y.minus Z) i z v = C.betaOrbit Y i z v - C.betaOrbit Z i z v := by
  simp only [betaOrbit, C.nuOrbit_sub, AutomorphismField.lie_minus,
    AutomorphismField.du_minus, ContinuousLinearMap.sub_apply, map_sub, smul_sub]
  abel

theorem psiOrbit_sub (i : ι) (z v : ℂ) :
    C.psiOrbit (Y.minus Z) i z v = C.psiOrbit Y i z v - C.psiOrbit Z i z v := by
  simp only [psiOrbit, AutomorphismField.lie_minus, smul_add, smul_sub]
  abel

/-- Equality of the three joint components after an infinitesimal
principal automorphism. There is no flat-connection condition here. -/
def Moves (T S : Triple V ι) : Prop :=
  ∀ i z v, (T i z).nu v - (S i z).nu v = C.nuOrbit Y i z v ∧
    (T i z).beta v - (S i z).beta v = C.betaOrbit Y i z v ∧
    (T i z).psi v - (S i z).psi v = C.psiOrbit Y i z v

def Related (T S : Triple V ι) : Prop :=
  ∃ B : AutomorphismField V A (F 0), C.Moves B T S

private theorem relatedRefl (T : Triple V ι) : C.Related T T := by
  let e : AutomorphismField V A (F 0) :=
    { base := { value := fun _ _ => 0, smooth := fun _ => contDiff_const,
                glue := by intro i j z h; simp }
      vertical := { coeff := fun _ _ => 0, smooth := fun _ => contDiff_const,
                    glue := by intro i j z h; simp } }
  refine ⟨e.minus e, fun i z v => ⟨?_, ?_, ?_⟩⟩
  · simp only [C.nuOrbit_sub, sub_self]
  · simp only [C.betaOrbit_sub, sub_self]
  · simp only [C.psiOrbit_sub, sub_self]

private theorem relatedDiff {T S U : Triple V ι}
    (h : C.Related T U) (k : C.Related S U) : C.Related T S := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨E,hE⟩ := k
  refine ⟨B.minus E, fun i z v => ⟨?_, ?_, ?_⟩⟩
  · rw [C.nuOrbit_sub, ← (hB i z v).1, ← (hE i z v).1]
    abel
  · rw [C.betaOrbit_sub, ← (hB i z v).2.1, ← (hE i z v).2.1]
    abel
  · rw [C.psiOrbit_sub, ← (hB i z v).2.2, ← (hE i z v).2.2]
    abel

/-- The orbit quotient of joint first-order tensors, before restriction
to the solution of the linearized Higgs equation. -/
def jointSetoid : Setoid (Triple V ι) where
  r := C.Related
  iseqv := by
    refine ⟨C.relatedRefl, ?_, ?_⟩
    · intro T S h
      exact C.relatedDiff (C.relatedRefl S) h
    · intro T S U h k
      exact C.relatedDiff h (C.relatedDiff (C.relatedRefl U) k)

def jointClass (T : Triple V ι) : Quotient C.jointSetoid :=
  Quotient.mk C.jointSetoid T

theorem base_eq {T S : Triple V ι} (h : C.Moves Y T S) :
    baseVelocity (C.surface 0) T = baseVelocity (C.surface 0) S := by
  apply sub_eq_zero.mp
  unfold baseVelocity
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have he : (fun i z => (T i z).nu) - (fun i z => (S i z).nu) =
      lieStructure (C.surface 0) Y.base := by
    funext i z
    apply ContinuousLinearMap.ext
    intro v
    exact (h i z v).1
  rw [he]
  exact Submodule.subset_span ⟨Y.base, rfl⟩

end HiggsCurve

section SpatialDifferentiation

private def line (z y : ℂ) (t : ℝ) := z + t • y

private theorem line_zero (z y : ℂ) : line z y 0 = z := by simp [line]

private theorem line_rate (z y : ℂ) : HasDerivAt (line z y) y 0 := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  have h : HasDerivAt (fun t : ℝ => t • y) ((1 : ℝ) • y) 0 :=
    L.hasFDerivAt.hasDerivAt
  have hd := (hasDerivAt_const (0 : ℝ) z).add h
  rw [zero_add, one_smul] at hd
  exact hd

private theorem space_rate {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {a : ℂ → W} (ha : ContDiff ℝ ∞ a) (z y : ℂ) :
    HasDerivAt (fun t => a (line z y t)) (fderiv ℝ a z y) 0 :=
  ((ha.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt_of_eq
    0 (line_rate z y) (line_zero z y).symm

private theorem space_apply {a : ℂ → (ℂ →L[ℝ] V)}
    (ha : ContDiff ℝ ∞ a) (z y v : ℂ) :
    HasDerivAt (fun t => a (line z y t) v) (fderiv ℝ a z y v) 0 := by
  simpa only [map_zero, zero_add, add_zero] using
    (space_rate ha z y).clm_apply (hasDerivAt_const (0 : ℝ) v)

private theorem verticalSpatial {a : ℂ → (ℂ →L[ℝ] V)} {j : ℂ → (ℂ →L[ℝ] ℂ)}
    (ha : ContDiff ℝ ∞ a) (hj : ContDiff ℝ ∞ j) (z y v : ℂ) :
    fderiv ℝ (verticalPart j a) z y v =
      Complex.I • fderiv ℝ a z y v - fderiv ℝ a z y (j z v) - a z (fderiv ℝ j z y v) := by
  have hc : ContDiff ℝ ∞ (fun _ : ℂ => complexScale V Complex.I) := contDiff_const
  have hb : ContDiff ℝ ∞ (verticalPart j a) :=
    (hc.clm_comp ha).sub (ha.clm_comp hj)
  have da := space_rate ha z y
  have dj := space_rate hj z y
  have h := fieldDerivative Complex.I v (fun t => a (line z y t))
    (fun t => j (line z y t)) da.differentiableAt dj.differentiableAt
  rw [da.deriv, dj.deriv, line_zero] at h
  exact (space_apply hb z y v).deriv.symm.trans h

end SpatialDifferentiation

namespace HiggsCurve

variable (C : HiggsCurve V A F) (Y : AutomorphismField V A (F 0))

def chernOrbit (i : ι) (z v : ℂ) : V :=
  Y.principalLie i ((C.chern 0).coeff i) z v

/-- Pullback of the adjoint involution with the reduction. -/
def daggerOrbit (i : ι) (z : ℂ) (x : V) : V :=
  fderiv ℝ (C.dagger 0 i) z (Y.base.value i z) x +
    C.dagger 0 i z (infinitesimalAd V G (Y.vertical.coeff i z) x) -
    infinitesimalAd V G (Y.vertical.coeff i z) (C.dagger 0 i z x)

/-- Naturality of the principal complex structure in the Chern
splitting, including the change of marking. -/
theorem betaOrbit_eq (i : ι) (z v : ℂ) :
    C.betaOrbit Y i z v = Complex.I • C.chernOrbit Y i z v -
      C.chernOrbit Y i z ((C.surface 0).value i z v) := by
  unfold betaOrbit AutomorphismField.lie
  rw [verticalSpatial ((C.chern 0).smooth i) ((C.surface 0).smooth i)]
  simp only [verticalPart_apply, chernOrbit, AutomorphismField.principalLie_eq,
    AutomorphismField.lie, nuOrbit, map_add, map_sub, map_smul, smul_add, smul_sub]
  abel

private theorem centralFlat (i : ι) (z v : ℂ) :
    (C.chern 0).coeff i z v + (2 * Complex.I)⁻¹ •
      ((C.phi 0).coeff i z v - C.dagger 0 i z ((C.phi 0).coeff i z v)) = 0 :=
  (C.associated.self_of_nhds i z v).symm.trans
    (centerConnection (V := V) (A := A) (F := F) i z v)

/-- Spatial derivative of the central type equation. -/
private theorem spatialType (i : ι) (z y v : ℂ) :
    (C.phi 0).coeff i z (fderiv ℝ ((C.surface 0).value i) z y v) =
      Complex.I • fderiv ℝ ((C.phi 0).coeff i) z y v -
        fderiv ℝ ((C.phi 0).coeff i) z y ((C.surface 0).value i z v) := by
  let q := (C.phi 0).coeff i
  let j := (C.surface 0).value i
  have dq := space_rate ((C.phi 0).smooth i) z y
  have dj := space_rate ((C.surface 0).smooth i) z y
  have hz : HasDerivAt (fun t => Complex.I • q (line z y t) v -
      q (line z y t) (j (line z y t) v)) (0 : V) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t =>
      sub_eq_zero.mpr (C.type10.self_of_nhds i (line z y t) v).symm
  have he := hz.deriv
  rw [fieldDerivative Complex.I v (fun t => q (line z y t))
    (fun t => j (line z y t)) dq.differentiableAt dj.differentiableAt] at he
  dsimp only [q,j] at he
  rw [dq.deriv, dj.deriv, line_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem higgsOrbit_type (i : ι) (z v : ℂ) :
    (C.phi 0).coeff i z (C.nuOrbit Y i z v) =
      Complex.I • Y.lie i ((C.phi 0).coeff i) z v -
        Y.lie i ((C.phi 0).coeff i) z ((C.surface 0).value i z v) := by
  have ht := C.type10.self_of_nhds i z
  simp only [nuOrbit, AutomorphismField.lie, map_add, map_sub,
    C.spatialType, ht, map_smul, smul_add, smul_sub]
  abel

/-- The moving (0,1) term restores the full Lie derivative of Φ. -/
theorem fullOrbit (i : ι) (z v : ℂ) :
    C.psiOrbit Y i z v + (2 * Complex.I)⁻¹ •
      (C.phi 0).coeff i z (C.nuOrbit Y i z v) =
        Y.lie i ((C.phi 0).coeff i) z v := by
  let x := Y.lie i ((C.phi 0).coeff i) z v
  let y := Y.lie i ((C.phi 0).coeff i) z ((C.surface 0).value i z v)
  rw [psiOrbit, C.higgsOrbit_type, ← smul_add]
  have he : Complex.I • x + y + (Complex.I • x - y) = (2 * Complex.I) • x := by
    rw [mul_smul, two_smul ℂ]
    abel
  change (2 * Complex.I)⁻¹ • (Complex.I • x + y + (Complex.I • x - y)) = x
  rw [he, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]

private theorem spatialFlat (i : ι) (z y v : ℂ) :
    fderiv ℝ ((C.chern 0).coeff i) z y v + (2 * Complex.I)⁻¹ •
      (fderiv ℝ ((C.phi 0).coeff i) z y v -
        (fderiv ℝ (C.dagger 0 i) z y ((C.phi 0).coeff i z v) +
          C.dagger 0 i z (fderiv ℝ ((C.phi 0).coeff i) z y v))) = 0 := by
  have da := space_apply ((C.chern 0).smooth i) z y v
  have dq := space_apply ((C.phi 0).smooth i) z y v
  have dP := space_rate (C.dagger_smooth 0 i) z y
  have ds : HasDerivAt (fun t => C.dagger 0 i (line z y t)
      ((C.phi 0).coeff i (line z y t) v))
      (fderiv ℝ (C.dagger 0 i) z y ((C.phi 0).coeff i z v) +
        C.dagger 0 i z (fderiv ℝ ((C.phi 0).coeff i) z y v)) 0 := by
    simpa only [line_zero, add_comm] using dP.clm_apply dq
  have hz : HasDerivAt (fun t => (C.chern 0).coeff i (line z y t) v +
      (2 * Complex.I)⁻¹ • ((C.phi 0).coeff i (line z y t) v -
        C.dagger 0 i (line z y t) ((C.phi 0).coeff i (line z y t) v))) (0 : V) 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : V)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun t => C.centralFlat i (line z y t) v
  exact (HasDerivAt.add da (scaleDerivative (2 * Complex.I)⁻¹
    (HasDerivAt.sub dq ds))).unique hz

private theorem naturalityAlgebra (P dP : V →L[ℝ] V) (b : V →L[ℂ] V) (e : V)
    {a q a₁ q₁ a₂ q₂ : V}
    (h₀ : a + (2 * Complex.I)⁻¹ • (q - P q) = 0)
    (h₁ : a₁ + (2 * Complex.I)⁻¹ • (q₁ - (dP q + P q₁)) = 0)
    (h₂ : a₂ + (2 * Complex.I)⁻¹ • (q₂ - P q₂) = 0) :
    (a₁ + a₂ - b a + e) + (2 * Complex.I)⁻¹ •
      ((q₁ + q₂ - b q) - ((dP q + P (b q) - b (P q)) + P (q₁ + q₂ - b q))) = e := by
  calc
    _ = (a₁ + (2 * Complex.I)⁻¹ • (q₁ - (dP q + P q₁))) +
        (a₂ + (2 * Complex.I)⁻¹ • (q₂ - P q₂)) -
        b (a + (2 * Complex.I)⁻¹ • (q - P q)) + e := by
          simp only [map_add, map_sub, map_smul, smul_add, smul_sub]
          abel
    _ = e := by rw [h₀,h₁,h₂,map_zero]; abel

/-- Naturality and Cartan's identity for the associated connection.
In parallel frames the curvature term vanishes. All spatial and
adjoint terms cancel, leaving d(D(Y)). -/
theorem flatCartan (i : ι) (z v : ℂ) :
    C.chernOrbit Y i z v + (2 * Complex.I)⁻¹ •
      (Y.lie i ((C.phi 0).coeff i) z v -
        (C.daggerOrbit Y i z ((C.phi 0).coeff i z v) +
          C.dagger 0 i z (Y.lie i ((C.phi 0).coeff i) z v))) = Y.du i z v := by
  rw [chernOrbit, AutomorphismField.principalLie_eq]
  exact naturalityAlgebra (C.dagger 0 i z)
    (fderiv ℝ (C.dagger 0 i) z (Y.base.value i z))
    (infinitesimalAd V G (Y.vertical.coeff i z)) (Y.du i z v)
    (C.centralFlat i z v) (C.spatialFlat i z (Y.base.value i z) v)
    (C.centralFlat i z (Y.dx i z v))

/-- The reference compact connection is pulled back together with the
reduction. Its self-adjoint velocity is independent of the choice of
compatible reference connection through the same central connection. -/
def metricPart (i : ι) (z v : ℂ) : V :=
  let a := deriv (fun t => (C.chern t).coeff i z) 0 v + C.chernOrbit Y i z v
  a + C.dagger 0 i z a

/-- Recover the Chern variation from β and the moving reduction.
Writing s = a + a*, the identity is 2ia = β + β* + is + s∘j. -/
def representativeChern (T : Triple V ι) (i : ι) (z v : ℂ) : V :=
  (2 * Complex.I)⁻¹ • ((T i z).beta v + C.dagger 0 i z ((T i z).beta v) +
    Complex.I • C.metricPart Y i z v + C.metricPart Y i z ((C.surface 0).value i z v))

def representativeHiggs (T : Triple V ι) (i : ι) (z v : ℂ) : V :=
  (T i z).psi v + (2 * Complex.I)⁻¹ • (C.phi 0).coeff i z ((T i z).nu v)

/-- Differentiate the complete associated connection in the specified
joint representative, using the pulled back reduction. -/
def variationValue (T : Triple V ι) (i : ι) (z v : ℂ) : V :=
  let q := (C.phi 0).coeff i z v
  let r := C.representativeHiggs T i z v
  let dP := deriv (fun t => C.dagger t i z) 0 q + C.daggerOrbit Y i z q
  C.representativeChern Y T i z v + (2 * Complex.I)⁻¹ •
    (r - (dP + C.dagger 0 i z r))

theorem recoverChern (P : V →L[ℝ] V)
    (hI : ∀ x, P (Complex.I • x) = -Complex.I • P x)
    (a b β : V) (hβ : β = Complex.I • a - b) :
    (2 * Complex.I)⁻¹ • (β + P β + Complex.I • (a + P a) + (b + P b)) = a := by
  have he : β + P β + Complex.I • (a + P a) + (b + P b) = (2 * Complex.I) • a := by
    rw [hβ, map_sub, hI, neg_smul, smul_add, mul_smul, two_smul ℂ]
    abel
  rw [he, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]

private theorem componentBeta (i : ι) (z v : ℂ) :
    (C.components i z).beta v = Complex.I • deriv (fun t => (C.chern t).coeff i z) 0 v -
      deriv (fun t => (C.chern t).coeff i z) 0 ((C.surface 0).value i z v) := rfl

theorem representativeChern_eq {T : Triple V ι} (h : C.Moves Y T C.components)
    (i : ι) (z v : ℂ) :
    C.representativeChern Y T i z v =
      deriv (fun t => (C.chern t).coeff i z) 0 v + C.chernOrbit Y i z v := by
  let a := fun w => deriv (fun t => (C.chern t).coeff i z) 0 w + C.chernOrbit Y i z w
  have hb : (T i z).beta v = Complex.I • a v - a ((C.surface 0).value i z v) := by
    rw [sub_eq_iff_eq_add.mp (h i z v).2.1, C.betaOrbit_eq, C.componentBeta]
    dsimp only [a]
    rw [smul_add]
    abel
  exact recoverChern (C.dagger 0 i z) (C.dagger_I 0 i z)
    (a v) (a ((C.surface 0).value i z v)) ((T i z).beta v) hb

theorem representativeHiggs_eq {T : Triple V ι} (h : C.Moves Y T C.components)
    (i : ι) (z v : ℂ) :
    C.representativeHiggs T i z v = C.fullHiggsVelocity i z v +
      Y.lie i ((C.phi 0).coeff i) z v := by
  calc
    _ = C.fullHiggsVelocity i z v +
        (C.psiOrbit Y i z v + (2 * Complex.I)⁻¹ •
          (C.phi 0).coeff i z (C.nuOrbit Y i z v)) := by
      change (T i z).psi v + (2 * Complex.I)⁻¹ • (C.phi 0).coeff i z ((T i z).nu v) =
        ((C.components i z).psi v + (2 * Complex.I)⁻¹ •
          (C.phi 0).coeff i z ((C.components i z).nu v)) + _
      rw [sub_eq_iff_eq_add.mp (h i z v).1, sub_eq_iff_eq_add.mp (h i z v).2.2,
        map_add, smul_add]
      abel
    _ = _ := by rw [C.fullOrbit]

private theorem firstCoeff_apply (i : ι) (z v : ℂ) :
    C.firstCoeff i z v = deriv (fun t => (C.chern t).coeff i z) 0 v +
      (2 * Complex.I)⁻¹ • (C.fullHiggsVelocity i z v -
        (deriv (fun t => C.dagger t i z) 0 ((C.phi 0).coeff i z v) +
          C.dagger 0 i z (C.fullHiggsVelocity i z v))) := rfl

/-- The representative change is computed from the three joint
tensors. In particular, no path realizing the new triple is needed. -/
theorem variation_eq {T : Triple V ι} (h : C.Moves Y T C.components)
    (i : ι) (z v : ℂ) :
    C.variationValue Y T i z v = C.firstCoeff i z v + Y.du i z v := by
  unfold variationValue
  dsimp only
  rw [C.representativeChern_eq Y h, C.representativeHiggs_eq Y h,
    C.firstCoeff_apply, ← C.flatCartan Y i z v]
  simp only [map_add, smul_add, smul_sub]
  abel

/-- The full connection variation changes by d_D(D(Y)). Consequently
its flat class is invariant under the change of joint representative,
for arbitrary marked character velocity. -/
theorem variationComparison {T : Triple V ι} (h : C.Moves Y T C.components)
    (a : AdForm V A (F 0))
    (ha : ∀ i z v, a.coeff i z v = C.variationValue Y T i z v) :
    (∀ i z, a.coeff i z = C.aTr.coeff i z + fderiv ℝ (Y.vertical.coeff i) z) ∧
    flatClass a = flatClass C.aTr := by
  have he (i : ι) (z : ℂ) : a.coeff i z = C.aTr.coeff i z +
      fderiv ℝ (Y.vertical.coeff i) z := by
    apply ContinuousLinearMap.ext
    intro v
    exact (ha i z v).trans (C.variation_eq Y h i z v)
  have hg : gaugeRelation a C.aTr := ⟨Y.vertical, he⟩
  exact ⟨he, Quot.sound hg⟩

/-- The potential of the moving parallel frame, corrected by a single
infinitesimal conjugator, gives the transported global primitive. -/
theorem transportedPrimitive (hb : characterVelocity V (monodromy p F) = 0) :
    ∃ u : AdSection V A (F 0), ∀ i z,
      C.aTr.coeff i z = fderiv ℝ (u.coeff i) z := by
  obtain ⟨u,hu⟩ := primitive_of_horizontal C.regular
    (hb.trans (constant_character V (monodromy p F 0)).symm)
  refine ⟨u, fun i z => ?_⟩
  exact (congrFun (C.firstCoeff_eq i) z).trans (hu i z)

/-- Combine the transported primitive and D(Y) as actual smooth
adjoint sections on the fixed marked bundle. -/
theorem addVerticalPrimitive {T : Triple V ι} (h : C.Moves Y T C.components)
    (u : AdSection V A (F 0))
    (hu : ∀ i z, C.aTr.coeff i z = fderiv ℝ (u.coeff i) z) :
    ∃ s : AdSection V A (F 0), ∀ i z v,
      C.variationValue Y T i z v = fderiv ℝ (s.coeff i) z v := by
  let s : AdSection V A (F 0) :=
    { coeff := fun i z => u.coeff i z + Y.vertical.coeff i z
      smooth := fun i => (u.smooth i).add (Y.vertical.smooth i)
      glue := by
        intro i j z hj
        rw [u.glue i j z hj, Y.vertical.glue i j z hj, map_add] }
  refine ⟨s, fun i z v => ?_⟩
  have hd : HasFDerivAt (s.coeff i)
      (fderiv ℝ (u.coeff i) z + fderiv ℝ (Y.vertical.coeff i) z) z :=
    ((u.smooth i).differentiable (by simp) z).hasFDerivAt.add
      ((Y.vertical.smooth i).differentiable (by simp) z).hasFDerivAt
  have he : C.firstCoeff i z = fderiv ℝ (u.coeff i) z := hu i z
  rw [C.variation_eq Y h, he]
  exact (congrArg (fun L : ℂ →L[ℝ] V => L v) hd.fderiv).symm

theorem variationPrimitive {T : Triple V ι} (h : C.Moves Y T C.components)
    (hb : characterVelocity V (monodromy p F) = 0) :
    ∃ s : AdSection V A (F 0), ∀ i z v,
      C.variationValue Y T i z v = fderiv ℝ (s.coeff i) z v := by
  obtain ⟨u,hu⟩ := C.transportedPrimitive hb
  exact C.addVerticalPrimitive Y h u hu

end HiggsCurve

set_option maxHeartbeats 2400000

/-! ## Real product coordinates and reduced joint first jets -/

/-- Velocities of complex structures in the fixed smooth marking.
Anticommutation is the differential of j² = -1. -/
structure Beltrami (j : SurfaceStructure A) where
  value : EndFields ι
  smooth : ∀ i, ContDiff ℝ ∞ (value i)
  anti : ∀ i z v, value i z (j.value i z v) = -j.value i z (value i z v)
  glue : ∀ i k z, A.point i z ∈ (A.chart k).source → ∀ v,
    fderiv ℝ (A.cross i k) z (value i z v) =
      value k (A.cross i k z) (fderiv ℝ (A.cross i k) z v)

/-- The real Teichmüller tangent in Beltrami coordinates, with the
infinitesimal changes of smooth marking divided out. -/
abbrev TeichTangent (j : SurfaceStructure A) :=
  {b : BaseClass j // ∃ μ : Beltrami j, (markingDirections j).mkQ μ.value = b}

def Beltrami.tangent {j : SurfaceStructure A} (μ : Beltrami j) : TeichTangent j :=
  ⟨(markingDirections j).mkQ μ.value, μ, rfl⟩

/-- A global triple in the Chern splitting. Its pointwise types and
the two semiharmonic equations are imposed by `Semiharmonic`. -/
structure JointTriple (R : ReducedSurface V A D K) where
  nu : Beltrami R.surface
  beta : AdForm V A D
  psi : AdForm V A D

namespace JointTriple

variable {R : ReducedSurface V A D K} (T : JointTriple R)

def fields : Triple V ι := fun i z =>
  ⟨T.nu.value i z, T.beta.coeff i z, T.psi.coeff i z⟩

end JointTriple

namespace ReducedSurface

variable (R : ReducedSurface V A D K)

/-- The real tangent of the product used to define the isomonodromic
splitting. The lift is available for every real base tangent. -/
abbrev ProductTangent := TeichTangent R.surface × CharacterTangent V p D

def lift (ν : TeichTangent R.surface) : R.ProductTangent :=
  (ν, constantTangent V p D)

def read (w : R.ProductTangent) : BaseClass R.surface × CharacterReadings V A D :=
  (w.1.val, evaluateCharacter V A D w.2.val)

theorem lift_coordinates (ν : TeichTangent R.surface) :
    R.read (R.lift ν) = (ν.val, 0) := by
  change (ν.val, evaluateCharacter V A D 0) = (ν.val, 0)
  rw [map_zero]

end ReducedSurface

namespace HiggsCurve

variable (C : HiggsCurve V A F) (Y : AutomorphismField V A (F 0))

def AtReduction (R : ReducedSurface V A (F 0) K) : Prop :=
  C.surface 0 = R.surface ∧ C.chern 0 = R.chern ∧
  C.phi 0 = R.phi ∧ C.dagger 0 = R.dagger

/-- The Lie derivative of the reduction involution as a real linear map. -/
def daggerOrbitMap (i : ι) (z : ℂ) : V →L[ℝ] V :=
  let b := (infinitesimalAd V G (Y.vertical.coeff i z)).restrictScalars ℝ
  fderiv ℝ (C.dagger 0 i) z (Y.base.value i z) +
    (C.dagger 0 i z).comp b - b.comp (C.dagger 0 i z)

theorem daggerOrbitMap_apply (i : ι) (z : ℂ) (x : V) :
    C.daggerOrbitMap Y i z x = C.daggerOrbit Y i z x := rfl

/-- Pullback in first jets adds t times the Lie derivative of each
central field. The Chern connection, full Higgs form and reduction
are all pulled back by the same infinitesimal principal automorphism. -/
def pulledExpression (i : ι) (z v : ℂ) (t : ℝ) : V :=
  let b := (C.chern t).coeff i z v + t • C.chernOrbit Y i z v
  let q := (C.phi t).coeff i z v + t • Y.lie i ((C.phi 0).coeff i) z v
  let P := C.dagger t i z + t • C.daggerOrbitMap Y i z
  b + (2 * Complex.I)⁻¹ • (q - P q)

private theorem jetRate {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ → W} {x : W} (hf : HasDerivAt f x 0) (y : W) :
    HasDerivAt (fun t => f t + t • y) (x + y) 0 := by
  have dy : HasDerivAt (fun t : ℝ => t • y) y 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const y
  exact hf.add dy

/-- Differentiation of the pulled-back fields recovers the formula
in (ν,β,ψ), including the moving type component and the derivative
of the adjoint. This calculation permits arbitrary monodromy. -/
theorem pulled_derivative {T : Triple V ι} (h : C.Moves Y T C.components)
    (i : ι) (z v : ℂ) :
    HasDerivAt (C.pulledExpression Y i z v) (C.variationValue Y T i z v) 0 := by
  let q : ℝ → V := fun t => (C.phi t).coeff i z v +
    t • Y.lie i ((C.phi 0).coeff i) z v
  let P : ℝ → (V →L[ℝ] V) := fun t => C.dagger t i z + t • C.daggerOrbitMap Y i z
  have q₀ : q 0 = (C.phi 0).coeff i z v := by simp only [q, zero_smul, add_zero]
  have P₀ : P 0 = C.dagger 0 i z := by simp only [P, zero_smul, add_zero]
  have da : HasDerivAt (fun t => (C.chern t).coeff i z v + t • C.chernOrbit Y i z v)
      (C.representativeChern Y T i z v) 0 := by
    rw [C.representativeChern_eq Y h]
    exact jetRate (evalDerivative (C.chern_diff i z) v) (C.chernOrbit Y i z v)
  have dq : HasDerivAt q (C.representativeHiggs T i z v) 0 := by
    rw [C.representativeHiggs_eq Y h, C.fullHiggsVelocity_eq]
    exact jetRate (evalDerivative (C.phi_diff i z) v) (Y.lie i ((C.phi 0).coeff i) z v)
  have dP : HasDerivAt P (deriv (fun t => C.dagger t i z) 0 + C.daggerOrbitMap Y i z) 0 :=
    jetRate (C.dagger_diff i z).hasDerivAt (C.daggerOrbitMap Y i z)
  have ds : HasDerivAt (fun t => P t (q t))
      ((deriv (fun t => C.dagger t i z) 0 + C.daggerOrbitMap Y i z)
        ((C.phi 0).coeff i z v) + C.dagger 0 i z (C.representativeHiggs T i z v)) 0 := by
    simpa only [q₀, P₀, add_comm] using dP.clm_apply dq
  rw [ContinuousLinearMap.add_apply, C.daggerOrbitMap_apply] at ds
  exact HasDerivAt.add da (scaleDerivative (2 * Complex.I)⁻¹ (HasDerivAt.sub dq ds))

end HiggsCurve

/-! ## Solution curves and the marked character leaf

Li–Sheng, lines 2674–2689 and the proof at line 2761. We use the
curve description of the tangent of the smooth quotient. The tangent
of the leaf is obtained by differentiating the inclusion of the slice
with fixed marked character. The joint tensors are taken modulo the
infinitesimal principal automorphisms, including changes of marking.
-/

namespace HiggsCurve

variable (C : HiggsCurve V A F) (Y : AutomorphismField V A (F 0))

/-- In central parallel frames, r(t) gives the compact reduction and
the compact projection of the central flat connection. The compact
projection of the moving connection adds its skew-adjoint part. -/
def CompactProjection (r : ℝ → ReducedSurface V A (F 0) K) : Prop :=
  (∀ i z, ContinuousAt (fun w : ℝ × ℂ => (r w.1).frame i w.2) (0,z) ∧
    ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => chartAt V ((r 0).frame i z)
      ((r w.1).frame i w.2)) (0,z)) ∧
  ∀ᶠ t in 𝓝 (0 : ℝ), C.surface t = (r t).surface ∧
    C.dagger t = (r t).dagger ∧
    ∀ i z v, (C.chern t).coeff i z v = (r t).chern.coeff i z v +
      (2 : ℝ)⁻¹ • (connection V A F t i z v -
        (r t).dagger i z (connection V A F t i z v))

/-- A smooth germ of Hitchin solutions on the fixed marked bundle.
The adjoint and Chern connection come from one family of compact
frames. The associated connection is the one obtained from F by
spatial differentiation, as required by `HiggsCurve.associated`. -/
structure HitchinThrough (R : ReducedSurface V A (F 0) K) : Prop where
  center : C.AtReduction R
  smooth : ∀ i z,
    ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => (C.surface w.1).value i w.2) (0,z) ∧
    ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => (C.chern w.1).coeff i w.2) (0,z) ∧
    ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => (C.phi w.1).coeff i w.2) (0,z) ∧
    ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => C.dagger w.1 i w.2) (0,z)
  metric : ∃ r : ℝ → ReducedSurface V A (F 0) K, r 0 = R ∧ C.CompactProjection r
  solves : ∀ᶠ t in 𝓝 (0 : ℝ),
    ReducedSurface.hitchinEquations (C.chern t) (C.phi t) (C.dagger t)

theorem central_harmonic {R : ReducedSurface V A (F 0) K}
    (h : C.HitchinThrough R) : R.Harmonic := by
  have he := h.solves.self_of_nhds
  rw [h.center.2.1, h.center.2.2.1, h.center.2.2.2] at he
  exact he

/-- The joint orbit relation uses just the central principal complex
structure and Higgs field. It is independent of the germ used to
compute their velocity. -/
theorem moves_at_center {R : ReducedSurface V A (F 0) K}
    (h₀ : C.AtReduction R) {T S : Triple V ι} :
    R.centerCurve.Moves Y T S ↔ C.Moves Y T S := by
  constructor <;> intro hm <;>
    simpa only [Moves, betaOrbit, psiOrbit, nuOrbit, ReducedSurface.centerCurve,
      h₀.1, h₀.2.1, h₀.2.2.1] using hm

theorem differential_glue (s : AdSection V A D) (i k : ι) (z : ℂ)
    (hk : A.point i z ∈ (A.chart k).source) (v : ℂ) :
    fderiv ℝ (s.coeff i) z v = adjoint V (D.go (A.turn i k z))
      (fderiv ℝ (s.coeff k) (A.cross i k z) (fderiv ℝ (A.cross i k) z v)) := by
  have ht : z ∈ (A.chart i).target := by simp only [A.full, Set.mem_univ]
  have hi : A.point i z ∈ (A.chart i).source := (A.chart i).symm.map_source ht
  have hc : ContinuousAt (A.point i) z := (A.chart i).symm.continuousAt ht
  have hp : Tendsto (A.point i) (𝓝 z) (𝓝 (A.point i z)) := hc
  let L := (adjoint V (D.go (A.turn i k z))).restrictScalars ℝ
  have he : s.coeff i =ᶠ[𝓝 z] fun w => L (s.coeff k (A.cross i k w)) := by
    have hmem : ∀ᶠ w in 𝓝 z, A.point i w ∈ (A.chart k).source :=
      hc.preimage_mem_nhds ((A.chart k).open_source.mem_nhds hk)
    have hloc := hp.eventually (A.locally_constant i k (A.point i z) hi hk)
    filter_upwards [hmem, hloc] with w hw hpath
    have hh : (A.turn i k w).Homotopic (A.turn i k z) := hpath
    change s.coeff i w = adjoint V (D.go (A.turn i k z)) (s.coeff k (A.cross i k w))
    rw [s.glue i k w hw, D.homotopy _ _ hh]
  have dc : DifferentiableAt ℝ (A.cross i k) z :=
    (A.smooth_change i k z hk).differentiableAt (by simp)
  have du := ((s.smooth k).differentiable (by simp) (A.cross i k z)).hasFDerivAt
  have ds : HasFDerivAt (s.coeff i)
      (L.comp ((fderiv ℝ (s.coeff k) (A.cross i k z)).comp
        (fderiv ℝ (A.cross i k) z))) z :=
    (L.hasFDerivAt.comp z (du.comp z dc.hasFDerivAt)).congr_of_eventuallyEq he
  exact congrArg (fun l : ℂ →L[ℝ] V => l v) ds.fderiv

/-- Construct the global one-form given by the full Chern, Higgs and
adjoint derivative in the new representative. Smoothness and descent
follow from the computed Cartan formula before any restriction on the
character velocity. -/
theorem variation_form {T : Triple V ι} (hm : C.Moves Y T C.components) :
    ∃ a : AdForm V A (F 0), ∀ i z v, a.coeff i z v = C.variationValue Y T i z v := by
  let a : AdForm V A (F 0) :=
    { coeff := fun i z => C.aTr.coeff i z + fderiv ℝ (Y.vertical.coeff i) z
      smooth := fun i => (C.aTr.smooth i).add
        ((Y.vertical.smooth i).fderiv_right (by simp))
      glue := by
        intro i k z hk v
        simp only [ContinuousLinearMap.add_apply, C.aTr.glue i k z hk,
          differential_glue Y.vertical i k z hk, map_add] }
  exact ⟨a, fun i z v => (C.variation_eq Y hm i z v).symm⟩

end HiggsCurve

open MeasureTheory
open scoped Interval

private def formDifference (a b : AdForm V A D) : AdForm V A D where
  coeff := fun i z => a.coeff i z - b.coeff i z
  smooth := fun i => (a.smooth i).sub (b.smooth i)
  glue := by
    intro i k z h v
    simp only [ContinuousLinearMap.sub_apply, a.glue i k z h, b.glue i k z h, map_sub]

private theorem increment_difference [FiniteDimensional ℝ V]
    (a b : AdForm V A D) (i : ι) (z w : ℂ) :
    increment (formDifference a b) i z w = increment a i z w - increment b i z w := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let l : ℝ → ℂ := fun t => z + t • (w - z)
  have cl : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have hi (c : AdForm V A D) :
      IntervalIntegrable (fun t => c.coeff i (l t) (w - z)) volume (0 : ℝ) 1 := by
    have hc : Continuous (fun t => c.coeff i (l t) (w - z)) :=
      ((c.smooth i).continuous.comp cl).clm_apply continuous_const
    exact hc.intervalIntegrable 0 1
  unfold increment
  simp only [formDifference, ContinuousLinearMap.sub_apply]
  exact intervalIntegral.integral_sub (hi a) (hi b)

private theorem walk_difference [FiniteDimensional ℝ V] (a b : AdForm V A D)
    {x y : X} (c : MarkedWalk A x y) :
    walkRate (formDifference a b) c = walkRate a c - walkRate b c := by
  induction c with
  | stay x => simp only [walkRate, sub_self]
  | edge i z w =>
    simp only [walkRate, increment_difference, map_sub]
    abel
  | cat c d hc hd =>
    simp only [walkRate, hc, hd, map_sub]
    abel

/-- Equal infinitesimal character readings give equal flat classes.
This also compares solution germs with different choices of frames. -/
theorem flatClass_eq_of_holonomy [ConnectedSpace X] [FiniteDimensional ℝ V]
    {a b : AdForm V A D} (h : holonomyDifferential a = holonomyDifferential b) :
    flatClass a = flatClass b := by
  have hz : holonomyDifferential (formDifference a b) = 0 := by
    have hw : (fun c : MarkedWalk A p p => walkRate (formDifference a b) c) =
        (fun c : MarkedWalk A p p => walkRate a c) -
        (fun c : MarkedWalk A p p => walkRate b c) :=
      funext fun c => walk_difference a b c
    unfold holonomyDifferential
    rw [hw, map_sub]
    exact sub_eq_zero.mpr h
  obtain ⟨s,hs⟩ := primitive_of_stationary (formDifference a b) hz
  have hg : gaugeRelation a b := by
    refine ⟨s, fun i z => ?_⟩
    rw [← hs i z]
    change a.coeff i z = b.coeff i z + (a.coeff i z - b.coeff i z)
    abel
  exact Quot.sound hg

/-- The derivative of the adjoint involution when the reduction is
pulled back by the same principal automorphism as the Higgs fields. -/
def HiggsCurve.pulledAdjointRate (C : HiggsCurve V A F)
    (Y : AutomorphismField V A (F 0)) (i : ι) (z : ℂ) : V →L[ℝ] V :=
  deriv (fun t => C.dagger t i z) 0 + C.daggerOrbitMap Y i z

/-- The connection derivative in a given joint triple and moving
reduction. Here s is the symmetric part of the Chern variation and
dP is the derivative of the adjoint. The formula includes the full
moving Higgs derivative r = ψ + Φν/(2i). It uses no holonomy data. -/
def ReducedSurface.IsFullVariation (R : ReducedSurface V A D K)
    (T : JointTriple R) (s : ι → ℂ → ℂ → V)
    (dP : ι → ℂ → (V →L[ℝ] V)) (a : AdForm V A D) : Prop :=
  ∀ i z v,
    let P := R.dagger i z
    let b := T.beta.coeff i z v
    let q := R.phi.coeff i z
    let r := T.psi.coeff i z v + (2 * Complex.I)⁻¹ • q (T.nu.value i z v)
    let c := (2 * Complex.I)⁻¹ • (b + P b + Complex.I • s i z v +
      s i z (R.surface.value i z v))
    a.coeff i z v = c + (2 * Complex.I)⁻¹ • (r - (dP i z (q v) + P r))

/-- Identify the intrinsic coefficient formula at the harmonic
reduction with the computation in the moving parallel frames. -/
theorem HiggsCurve.fullVariation_iff (C : HiggsCurve V A F)
    {R : ReducedSurface V A (F 0) K} (h₀ : C.AtReduction R)
    (T : JointTriple R) (Y : AutomorphismField V A (F 0))
    (a : AdForm V A (F 0)) :
    R.IsFullVariation T (C.metricPart Y) (C.pulledAdjointRate Y) a ↔
      ∀ i z v, a.coeff i z v = C.variationValue Y T.fields i z v := by
  constructor <;> intro h <;>
    simpa only [ReducedSurface.IsFullVariation, HiggsCurve.pulledAdjointRate,
      ContinuousLinearMap.add_apply, HiggsCurve.daggerOrbitMap_apply,
      HiggsCurve.variationValue, HiggsCurve.representativeChern,
      HiggsCurve.representativeHiggs, JointTriple.fields,
      h₀.1, h₀.2.2.1, h₀.2.2.2] using h

/-- Equality in the flat deformation quotient means precisely that
one smooth global adjoint section differentiates to the difference.
In particular the quotient introduces no additional identifications. -/
theorem flatClass_eq_iff (a b : AdForm V A D) :
    flatClass a = flatClass b ↔ gaugeRelation a b := by
  have hself (c : AdForm V A D) : gaugeRelation c c := by
    let s : AdSection V A D :=
      { coeff := fun _ _ => 0
        smooth := fun _ => contDiff_const
        glue := by intro i j z h; simp }
    refine ⟨s, fun i z => ?_⟩
    have hz : HasFDerivAt (fun _ : ℂ => (0 : V)) (0 : ℂ →L[ℝ] V) z :=
      hasFDerivAt_const ..
    change c.coeff i z = c.coeff i z + fderiv ℝ (fun _ : ℂ => (0 : V)) z
    rw [hz.fderiv, add_zero]
  have hdiff {c d e : AdForm V A D} (h : gaugeRelation c e)
      (k : gaugeRelation d e) : gaugeRelation c d := by
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := k
    let s : AdSection V A D :=
      { coeff := fun i z => u.coeff i z - v.coeff i z
        smooth := fun i => (u.smooth i).sub (v.smooth i)
        glue := by
          intro i j z hj
          rw [u.glue i j z hj, v.glue i j z hj, map_sub] }
    refine ⟨s, fun i z => ?_⟩
    have hd : HasFDerivAt (s.coeff i)
        (fderiv ℝ (u.coeff i) z - fderiv ℝ (v.coeff i) z) z :=
      ((u.smooth i).differentiable (by simp) z).hasFDerivAt.sub
        ((v.smooth i).differentiable (by simp) z).hasFDerivAt
    rw [hu i z, hv i z, hd.fderiv]
    abel
  let rel : Setoid (AdForm V A D) :=
    { r := gaugeRelation
      iseqv := by
        refine ⟨hself, ?_, ?_⟩
        · intro c d h
          exact hdiff (hself d) h
        · intro c d e h k
          exact hdiff h (hdiff (hself e) k) }
  constructor
  · intro h
    have he : Quotient.mk rel a = Quotient.mk rel b := h
    have hr : rel.r a b := Quotient.exact he
    exact hr
  · intro h
    exact Quot.sound h

/-- The intrinsic full variation formula is equivalent to actual
differentiation of the pulled-back Chern, Higgs and reduction fields. -/
theorem HiggsCurve.fullVariation_iff_derivative (C : HiggsCurve V A F)
    {R : ReducedSurface V A (F 0) K} (h₀ : C.AtReduction R)
    (T : JointTriple R) (Y : AutomorphismField V A (F 0))
    (hm : C.Moves Y T.fields C.components) (a : AdForm V A (F 0)) :
    R.IsFullVariation T (C.metricPart Y) (C.pulledAdjointRate Y) a ↔
      ∀ i z v, HasDerivAt (C.pulledExpression Y i z v) (a.coeff i z v) 0 := by
  rw [C.fullVariation_iff h₀ T Y a]
  constructor
  · intro he i z v
    rw [he i z v]
    exact C.pulled_derivative Y hm i z v
  · intro hd i z v
    exact (hd i z v).unique (C.pulled_derivative Y hm i z v)

namespace ReducedSurface

variable (R : ReducedSurface V A D K)

/-- Pull back the symmetric Chern velocity with the principal fields. -/
def pullSymmetricRate (Y : AutomorphismField V A D) (s : ι → ℂ → ℂ → V)
    (i : ι) (z v : ℂ) : V :=
  let c := R.centerCurve.chernOrbit Y i z v
  s i z v + (c + R.dagger i z c)

/-- The infinitesimal pullback of the compact reduction involution. -/
def pullDaggerRate (Y : AutomorphismField V A D)
    (dP : ι → ℂ → (V →L[ℝ] V)) (i : ι) (z : ℂ) : V →L[ℝ] V :=
  dP i z + R.centerCurve.daggerOrbitMap Y i z

/-- The change of representative in Li–Sheng's proof of Proposition 6.25.
The calculation holds at arbitrary metric velocities and arbitrary
character velocity. Only the three joint tensors are compared in the
ordinary tangent quotient. The two reduction velocities are pulled
back by the same principal vector field. -/
theorem pullFullVariation {S T : JointTriple R}
    {s : ι → ℂ → ℂ → V} {dP : ι → ℂ → (V →L[ℝ] V)}
    {a b : AdForm V A D} (Y : AutomorphismField V A D)
    (hm : R.centerCurve.Moves Y T.fields S.fields)
    (ha : R.IsFullVariation S s dP a)
    (hb : R.IsFullVariation T (R.pullSymmetricRate Y s) (R.pullDaggerRate Y dP) b) :
    (∀ i z, b.coeff i z = a.coeff i z + fderiv ℝ (Y.vertical.coeff i) z) ∧
    flatClass b = flatClass a := by
  simp only [IsFullVariation, pullSymmetricRate, pullDaggerRate] at ha hb
  have he (i : ι) (z : ℂ) : b.coeff i z =
      a.coeff i z + fderiv ℝ (Y.vertical.coeff i) z := by
    apply ContinuousLinearMap.ext
    intro v
    have hν : T.nu.value i z v = R.centerCurve.nuOrbit Y i z v + S.nu.value i z v :=
      sub_eq_iff_eq_add.mp (hm i z v).1
    have hβ : T.beta.coeff i z v = R.centerCurve.betaOrbit Y i z v +
        S.beta.coeff i z v := sub_eq_iff_eq_add.mp (hm i z v).2.1
    have hψ : T.psi.coeff i z v = R.centerCurve.psiOrbit Y i z v +
        S.psi.coeff i z v := sub_eq_iff_eq_add.mp (hm i z v).2.2
    have hr : T.psi.coeff i z v + (2 * Complex.I)⁻¹ •
        R.phi.coeff i z (T.nu.value i z v) =
        Y.lie i (R.phi.coeff i) z v + (S.psi.coeff i z v +
          (2 * Complex.I)⁻¹ • R.phi.coeff i z (S.nu.value i z v)) := by
      have hf : R.centerCurve.psiOrbit Y i z v + (2 * Complex.I)⁻¹ •
          R.phi.coeff i z (R.centerCurve.nuOrbit Y i z v) =
          Y.lie i (R.phi.coeff i) z v := R.centerCurve.fullOrbit Y i z v
      rw [hψ, hν, map_add, smul_add, ← hf]
      abel
    have hc := HiggsCurve.recoverChern (R.dagger i z) (R.dagger_I i z)
      (R.centerCurve.chernOrbit Y i z v)
      (R.centerCurve.chernOrbit Y i z (R.surface.value i z v))
      (R.centerCurve.betaOrbit Y i z v) (R.centerCurve.betaOrbit_eq Y i z v)
    have hd : R.centerCurve.chernOrbit Y i z v + (2 * Complex.I)⁻¹ •
        (Y.lie i (R.phi.coeff i) z v -
          (R.centerCurve.daggerOrbit Y i z (R.phi.coeff i z v) +
            R.dagger i z (Y.lie i (R.phi.coeff i) z v))) = Y.du i z v :=
      R.centerCurve.flatCartan Y i z v
    rw [← hc] at hd
    change b.coeff i z v = a.coeff i z v + Y.du i z v
    rw [hb i z v, ha i z v, hβ, hr, ← hd]
    simp only [ContinuousLinearMap.add_apply, HiggsCurve.daggerOrbitMap_apply,
      map_add, smul_add, smul_sub]
    abel
  have hg : gaugeRelation b a := ⟨Y.vertical, he⟩
  exact ⟨he, Quot.sound hg⟩

end ReducedSurface

end ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass

end
