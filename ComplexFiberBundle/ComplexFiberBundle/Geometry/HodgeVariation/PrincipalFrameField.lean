import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalFrameJets

noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
open TensorJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


namespace Coordinates
variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {X : ν → ℂ × Z → ℂ × Z} (hX : Field A X)

/-- The projected base velocity is read at the unit section. -/
def projected (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {X : ν → ℂ × Z → ℂ × Z} (hX : Field A X) : TangentField j where
  v i z := (C.field X i z).1
  smooth i z hz := (C.field_smooth hX i z hz).fst
  law i k x hi hk := (C.field_change hg hX k i x hk hi).1

open scoped Classical in
def vertical (X : ν → ℂ × Z → ℂ × Z) (i : ι) (z : ℂ) : L :=
  if z ∈ (j.e i).target then C.τ (C.field X i z).2 else 0

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
theorem vertical_eq (X : ν → ℂ × Z → ℂ × Z) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) :
    C.vertical X i z = C.τ (C.field X i z).2 := by simp [vertical,hz]

def functional (ℓ : L →ₗ[ℂ] ℂ) : Z →L[ℂ] ℂ :=
  (ℓ.comp C.τ.toLinearMap).toContinuousLinearMap

/-- The vertical coefficient is the zero-order term of the principal
first-order operator with the actual projected symbol. -/
def term (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {X : ν → ℂ × Z → ℂ × Z} (hX : Field A X) :
    FrameTerm D (fieldSymbol (C.projected hg hX)) where
  val := C.vertical X
  off i z hz := by simp [vertical,hz]
  smooth i z hz ℓ := by
    have hh := ((C.functional ℓ).restrictScalars ℝ).contDiff (n := ∞)
    have h := hh.contDiffAt.comp z (C.field_smooth hX i z hz).snd
    apply h.congr_of_eventuallyEq
    filter_upwards [(j.e i).open_target.eventually_mem hz] with w hw
    rw [C.vertical_eq X i w hw]
    rfl
  law i k x hi hk := by
    rw [C.vertical_eq X i _ ((j.e i).map_source hi),
      C.vertical_eq X k _ ((j.e k).map_source hk),one_smul]
    exact (C.field_change hg hX i k x hi hk).2

/-- Coefficients in the original holomorphic product coordinates.
The first line reads the anti-linear component of δJ and the second
reads the full variation of Φ, including the variation of type. -/
def Reads (P : HiggsData J) (w : Values A Z) (a : FrameDeformation P D) : Prop :=
  ∀ i z (hz : z ∈ (j.e i).target),
    let r := w (C.idx i) (C.origin i z hz)
    (r (1,0)).1.1 = a.m.v i z ∧
    C.τ (r (1,0)).1.2 = a.B.val i z ∧
    ∀ t : ℂ, C.τ (r (t,0)).2 = t • a.p.val i z + (star t) • beltramiHiggs P a.m i z

/-- Fixed tensors expressed in actual holomorphic product charts. -/
structure Normal (P : HiggsData J) (p : FixedTensor ν (ℂ × Z) Z) : Prop where
  complex : ∀ i z, z ∈ (j.e i).target →
    ∀ᶠ y in 𝓝 (axis H e z), ∀ t : ℂ × Z, p.J (C.idx i) y t = Complex.I • t
  form : ∀ i z, z ∈ (j.e i).target →
    ∀ᶠ y in 𝓝 (axis H e z), ∀ t : ℂ × Z,
      p.Φ (C.idx i) y t =
        t.1 • adjointAt H e ((H.c e).symm y.2)⁻¹ (C.τ.symm (fullHiggs P i y.1))
  smooth : ∀ i z, z ∈ (j.e i).target →
    DifferentiableAt ℂ (fun w => C.τ.symm (fullHiggs P i w)) z

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
