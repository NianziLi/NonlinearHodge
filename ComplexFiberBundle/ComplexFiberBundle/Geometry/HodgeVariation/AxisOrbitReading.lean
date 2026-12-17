import ComplexFiberBundle.Geometry.HodgeVariation.UnitSectionVelocity
import ComplexFiberBundle.Geometry.HodgeVariation.ComplexOrbitVelocity
noncomputable section
open Set Filter LieAlgebra
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
open TensorJet FramedJet CompactJet

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {Q S Z G ν η ι : Type*} [TopologicalSpace Q] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {j : CurveAtlas S ι} {J : AdjointFrames j L} {D : PrincipalJet J}
    {P : HiggsData J} {A : Atlas Q (ℂ × Z) S G ν} {H : Charts G Z η} {e : η}


open ProductChart

variable {m : ℕ} {κ : Type*} {M : Charts S (Fin 2 → ℝ) κ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set (Fin m → ℂ)} {b : Fin m → ℂ}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    (C : Coordinates A H e D) (pr : Principal A M H) (hg : ComplexSemisimple H e)
    (h : HolomorphicPair A F U K R θ)
    (ha : HolomorphicAction F A H U K R θ) (hp : PrincipalHiggs A H e U θ)

    (hb : b ∈ U) {φ : ι → ℂ → Z}
    (i : ι) {z : ℂ} (hz : z ∈ (j.e i).target)

variable (hn : Normal C R θ b φ)

def corrected (φ : ι → ℂ → Z) (i : ι) (z : ℂ) (x : (ℂ × Z) × Z) :=
  (x.1, x.2 - x.1.1 • ((2 * Complex.I)⁻¹ • φ i z))

omit [FiniteDimensional ℂ L] [FiniteDimensional ℂ Z] [IsTopologicalGroup G] in
theorem corrected_complex (φ : ι → ℂ → Z) (i : ι) (z : ℂ) (x y : (ℂ × Z) × Z) :
    corrected φ i z (Complex.I • x - y) =
    Complex.I • corrected φ i z x - corrected φ i z y := by
  apply Prod.ext
  · rfl
  · let p := (2 * Complex.I)⁻¹ • φ i z
    change Complex.I • x.2 - y.2 - (Complex.I * x.1.1 - y.1.1) • p =
      Complex.I • (x.2 - x.1.1 • p) - (y.2 - y.1.1 • p)
    rw [sub_smul,smul_sub,mul_smul Complex.I x.1.1 p]
    abel
open scoped Classical in
def readValue (φ : ι → ℂ → Z) (w : Values A Z) (i : ι) (z : ℂ) :=
  if hz : z ∈ (j.e i).target then
    corrected φ i z (w (C.idx i) (C.origin i z hz) (1,0))
  else 0

omit [FiniteDimensional ℂ L] [FiniteDimensional ℂ Z] [IsTopologicalGroup G] in
include hz in
theorem read_speed (φ : ι → ℂ → Z) (v : Base m) :
    readValue C φ (speed A R θ b v) i z =
    (C.readJ R b v i z,readΦ C φ R θ b v i z) := by
  rw [readValue,dite_eq_left hz]
  rfl

omit [FiniteDimensional ℂ L] [FiniteDimensional ℂ Z] [IsTopologicalGroup G] in
include hn hz in
theorem read_rotate (w u : Values A Z) :
    readValue C φ (I A R b w - u) i z =
    Complex.I • readValue C φ w i z - readValue C φ u i z := by
  simp only [readValue,dite_eq_left hz]
  rw [← corrected_complex]
  congr 1
  let x := C.origin i z hz
  have he : R (C.idx i) (b,x.val) (w (C.idx i) x (1,0)).1 =
      Complex.I • (w (C.idx i) x (1,0)).1 :=
    hn.complex i z hz _
  change (R (C.idx i) (b,x.val) (w (C.idx i) x (1,0)).1,
    Complex.I • (w (C.idx i) x (1,0)).2) - u (C.idx i) x (1,0) = _
  rw [he]
  rfl

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include hn hz in
theorem read_defect [T2Space Q] [CompactSpace S] (v : Base m) :
    readValue C φ (orbitMap A R θ b ⟨orbitField K b v,induced h hb v⟩) i z =
      Complex.I • (C.readJ R b v i z,readΦ C φ R θ b v i z) -
      (C.readJ R b (Complex.I • v) i z,readΦ C φ R θ b (Complex.I • v) i z) := by
  rw [defect_eq h hb,read_rotate C i hz hn,read_speed C i hz,read_speed C i hz]

omit [FiniteDimensional ℂ L] [IsTopologicalGroup G] in
include h hb hn hz in
theorem smooth_read (v : Base m) :
    ContDiffAt ℝ ∞ (fun w => (C.readJ R b v i w,readΦ C φ R θ b v i w)) z := by
  have hj : ∀ u, chartJ C R i b z (chartJ C R i b z u) = -u :=
    fun u => (laws h hb (C.mem i _ hz) u).1
  have hu : UnitDomain C R b i b z := by
    unfold UnitDomain
    rw [factor_center hj]
    exact isUnit_one
  have hs := smooth_coord C h hb i hz hb hu
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (coord C R θ b i)) (b,z) :=
    hs.fderiv_right (by simp)
  have hc : ContDiffAt ℝ ∞ (fun x : ℂ => (b,x)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  have ht := (hd.comp (f := fun x : ℂ => (b,x)) z hc).clm_apply
    (contDiffAt_const (c := (v,(0 : ℂ))))
  apply ht.congr_of_eventuallyEq
  filter_upwards [(j.e i).open_target.eventually_mem hz] with w hw
  exact (derivative C h hb i hw hn v).symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Exponential.UnitSection
end
