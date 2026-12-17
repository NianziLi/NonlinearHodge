import ComplexFiberBundle.Geometry.HodgeVariation.MarkedInvariantTransport
import ComplexFiberBundle.Geometry.HodgeVariation.JointRealHolomorphic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart Exponential Exponential.UnitSection CompactJet FramedJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]

/-- A point and a recharted tensor on the fixed bundle, related by a
genuine smooth gauge isomorphism followed by the change of atlas. -/
def Presents {ν : Type*} (A' : Atlas P (ℂ × Z) S G ν) (q : Joint F A c H e)
    (w : FixedTensor ν (ℂ × Z) Z) : Prop :=
  ∃ (u : Subtype (stablePair A (c q.1) H e F)) (v : FixedTensor ι E Z),
    Quot.mk _ u = q.2.val ∧ gaugeIso A v u.val ∧ FrameAtlas.Carries A A' v w

section
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
variable {ν δ : Type*} {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {j : CurveAtlas S δ} {J : AdjointFrames j L}
    {K : PrincipalJet J}
    {A' : Atlas P (ℂ × Z) S G ν}

def tensorJ (C : Coordinates A' H e K) (w : FixedTensor ν (ℂ × Z) Z) (i : δ) (z : ℂ) :=
  w.J (C.idx i) (axis H e z)

def tensorForm (C : Coordinates A' H e K) (w : FixedTensor ν (ℂ × Z) Z) (i : δ) (z : ℂ) :=
  w.Φ (C.idx i) (axis H e z)

def tensorLog (C : Coordinates A' H e K) (w₀ w : FixedTensor ν (ℂ × Z) Z)
    (i : δ) (z : ℂ) :=
  (logJ (tensorJ C w₀ i z) (tensorJ C w i z) (1,0),
    logForm (tensorJ C w₀ i z) (tensorJ C w i z)
      (tensorForm C w₀ i z) (tensorForm C w i z) (1,0))

def tensorPath (C : Coordinates A' H e K) (w₀ : FixedTensor ν (ℂ × Z) Z)
    (ψ : ℝ → P → P) (t : ℝ) (i : δ) (z : ℂ) :=
  pathCoord (m := 0) C (fun k x => w₀.J k x.2) (fun k x => w₀.Φ k x.2) 0 ψ i (t,z)

/-- Local invariant functions in exponential coordinates. The test
uses individual stable pairs, gauge equivalence and actual flows.
There is no quantification over holomorphic parameter families. -/
def InvariantGerm (D : Charts S (Fin 2 → ℝ) κ)
    (C : Coordinates A' H e K) (w₀ : FixedTensor ν (ℂ × Z) Z)
    (f : Joint F A c H e → Option ℂ) : Prop :=
  ∃ (k n : ℕ) (i : Fin k → δ) (W : Fin k → Set ℂ)
    (l : Fin k → ((ℂ × Z) × Z →L[ℂ] ℂ)) (μ : ∀ a, Measure (W a))
    (O s : Set (JetSpace μ n)) (g : JetSpace μ n → ℂ),
    (∀ a, CompactSpace (W a)) ∧ (∀ a, IsFiniteMeasure (μ a)) ∧
    (∀ a, W a ⊆ (j.e (i a)).target) ∧ O ∈ 𝓝 0 ∧ DifferentiableWithinAt ℂ g s 0 ∧
    (∀ q w, Presents A' q w →
      (∀ a, ∀ z ∈ W a, IsUnit (factor (tensorJ C w₀ (i a) z) (tensorJ C w (i a) z))) →
      ∀ y ∈ O, Rows i l y (tensorLog C w₀ w) → y ∈ s ∧ f q = some (g y)) ∧
    ∀ X r ψ χ, Field A' X → BundleFlow A' X r ψ χ → SmoothIsotopy D r χ →
      ∀ᶠ t in 𝓝 0, ∀ z : JetSpace μ n, Rows i l z (tensorPath C w₀ ψ t) →
        z ∈ s ∧ g z = g 0

end

def InvariantFunction (h : Principal A D H) (hg : ComplexSemisimple H e)
    (f : Joint F A c H e → Option ℂ) : Prop :=
  ∀ q z, f q = some z →
    ∀ u : Subtype (stablePair A (c q.1) H e F), Quot.mk _ u = q.2.val →
    ∀ (j₀ : CurveAtlas S α), j₀.e = c q.1 →
    ∀ l : CurveAtlas S (α × ℂ), Refines j₀ l Prod.fst →
    ∀ (hj : FramedAtlas.CurveCompatible l D) (U : FramedAtlas A l H u.val),
      letI := hg.chartRing
      letI := hg.chartAlgebra
      let ha := U.compatible h hg u.property.1 hj
      let A' := U.frameAtlas h ha
      let C := U.jetCoordinates h ha hg
      ∀ w₀, FrameAtlas.Carries A A' u.val w₀ → InvariantGerm D C w₀ f

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
