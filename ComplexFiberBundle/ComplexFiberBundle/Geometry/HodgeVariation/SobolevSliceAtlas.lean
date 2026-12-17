import ComplexFiberBundle.Geometry.HodgeVariation.SliceLiftDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.SliceTangent
import ComplexFiberBundle.Geometry.HodgeVariation.FullDiskComponents
import ComplexFiberBundle.Geometry.HodgeVariation.InvariantGermProduct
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

section
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
variable {ν δ : Type*} {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    {j : CurveAtlas S δ} {J : AdjointFrames j L}
    {K : PrincipalJet J}
    {A' : Atlas P (ℂ × Z) S G ν}

open SliceChart

/-- An array and a class represent the same smooth pair after the
original gauge identification and a change of principal atlas. -/
def RepresentsArray (C : Coordinates A' H e K)
    (w₀ : FixedTensor ν (ℂ × Z) Z) {k : ℕ} (i : Fin k → δ)
    {W : Fin k → Set ℂ} {μ : ∀ a, Measure (W a)} {n : ℕ}
    (y : FullArray Z μ n) (q : Joint F A c H e) : Prop :=
  ∃ w, Presents A' q w ∧
    (∀ a, ∀ z ∈ W a, IsUnit (factor (tensorJ C w₀ (i a) z) (tensorJ C w (i a) z))) ∧
    FullRows i y (tensorLog C w₀ w)

/-- The Sobolev local product form of a quotient chart. The order,
disks and real product chart belong to the atlas. No parameter family
or scalar function is part of this structure. -/
structure SliceModel (C : Coordinates A' H e K) (φ : δ → ℂ → Z)
    (w₀ : FixedTensor ν (ℂ × Z) Z) (q : Joint F A c H e) where
  k : ℕ
  n : ℕ
  i : Fin k → δ
  W : Fin k → Set ℂ
  μ : ∀ a, Measure (W a)
  compact : ∀ a, CompactSpace (W a)
  finite : ∀ a, IsFiniteMeasure (μ a)
  area : ∀ a, DiskArea (μ a)
  domain : ∀ a, W a ⊆ (j.e (i a)).target
  cover : ∀ x : S, ∃ a, x ∈ (j.e (i a)).source ∧ j.e (i a) x ∈ interior (W a)
  product : LocalProduct
    (orbitRows C φ w₀ (W := fun p : Fin k × Component Z => W p.1)
      (fun a => i a.1) (fun a => projection Z a.2) (fun a => μ a.1) n)
    (RepresentsArray (W := W) (μ := μ) (n := n) C w₀ i)
    q

end

/-- Centered slice charts on the same fixed smooth model. The
transition to product principal frames is fixed by the central point
and its chosen holomorphic frames. -/
def SliceAtlas (h : Principal A D H) (hg : ComplexSemisimple H e) :=
  ∀ q : Joint F A c H e,
    ∀ u : Subtype (stablePair A (c q.1) H e F), Quot.mk _ u = q.2.val →
    ∀ (j₀ : CurveAtlas S α), j₀.e = c q.1 →
    ∀ l : CurveAtlas S (α × ℂ), Refines j₀ l Prod.fst →
    ∀ (hj : FramedAtlas.CurveCompatible l D) (U : FramedAtlas A l H u.val),
      letI := hg.chartRing
      letI := hg.chartAlgebra
      let ha := U.compatible h hg u.property.1 hj
      let A' := U.frameAtlas h ha
      let C := U.jetCoordinates h ha hg
      ∀ w₀, FrameAtlas.Carries A A' u.val w₀ → SliceModel C U.φ w₀ q

variable {h : Principal A D H} {hg : ComplexSemisimple H e}

/-- Ordinary scalar holomorphy tested on the complex slice in the
given atlas. The finite stabilizer may identify distinct slice points. -/
def SliceAtlas.Hol (P : SliceAtlas (c := c) (F := F) h hg) (f : Joint F A c H e → Option ℂ) : Prop :=
  letI := hg.chartRing
  letI := hg.chartAlgebra
  ∀ q z, f q = some z →
    ∀ u hu j₀ hj₀ l hl hj U w₀ hw₀, (P q u hu j₀ hj₀ l hl hj U w₀ hw₀).product.Hol f

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
