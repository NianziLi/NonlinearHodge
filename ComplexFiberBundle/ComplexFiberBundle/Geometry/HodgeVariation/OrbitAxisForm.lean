import ComplexFiberBundle.Geometry.HodgeVariation.SliceTangent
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
    {p : FixedTensor ν (ℂ × Z) Z} (hn : C.Normal P p)
    (M : HitchinConnection P D)

open CompactJet Exponential.UnitSection
private theorem axis_complex_parts (d : ℂ →L[ℝ] ℂ) (a : ℂ) :
    let b := (Complex.I * d 1 - d Complex.I) * (2 * Complex.I)⁻¹
    d a = a * (d 1 - b) + star a * b := by
  intro b
  have ha : a.re • (1 : ℂ) + a.im • Complex.I = a := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  have hstar : star a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    rw [Complex.star_def]
    apply Complex.ext <;> simp
  conv_lhs => rw [← ha,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  rw [hstar]
  conv_rhs => lhs; lhs; rw [← Complex.re_add_im a]
  dsimp [b]
  field_simp
  ring

omit [FiniteDimensional ℂ Z] in
private theorem axis_form_parts (d : ℂ →L[ℝ] ℂ) (c k : Z) (a : ℂ) :
    let m := Complex.I * d 1 - d Complex.I
    let t := m • ((2 * Complex.I)⁻¹ • k)
    a • c + d a • k = a • (c + d 1 • k - t) + star a • t := by
  intro m t
  rw [axis_complex_parts d a]
  dsimp only [t,m]
  simp only [add_smul,sub_smul,mul_smul,smul_sub,smul_add]
  abel

omit [FiniteDimensional ℂ L] in
include hg hn in
theorem orbit_form_axis (X : fields A) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (t : ℂ) :
    let r := fixedOrbit A p X (C.idx i) (C.origin i z hz)
    let m := (r (1,0)).1.1
    let y := m • ((2 * Complex.I)⁻¹ • C.coefficient P i z)
    (r (t,0)).2 = t • ((r (1,0)).2 - y) + star t • y := by
  intro r m y
  let k := C.coefficient P i
  have hX : Field A X.val := X.property
  let W := (C.projected hg hX).v i
  let d := fderiv ℝ W z
  have hm : m = Complex.I * d 1 - d Complex.I := by
    let a := axis H e z
    have hj (u : ℂ × Z) : p.J (C.idx i) a u = Complex.I • u :=
      (hn.complex i z hz).self_of_nhds u
    have he : (r (1,0)).1 =
        Complex.I • fderiv ℝ (C.field X.val i) z 1 -
          fderiv ℝ (C.field X.val i) z Complex.I := by
      change -fderiv ℝ (X.val (C.idx i)) a (p.J (C.idx i) a (1,0)) +
        (fderiv ℝ (constJ p (C.idx i)) (0,a) (0,X.val (C.idx i) a) (1,0) +
        p.J (C.idx i) a (fderiv ℝ (X.val (C.idx i)) a (1,0))) = _
      rw [C.J_derivative hn i z hz,hj,hj,zero_apply,zero_apply,zero_add,add_comm,
        ← sub_eq_add_neg]
      have hi : Complex.I • ((1 : ℂ),(0 : Z)) = (Complex.I,(0 : Z)) := by simp
      rw [hi,← C.field_derivative hX i z hz,← C.field_derivative hX i z hz]
    dsimp only [m,d,W]
    rw [C.projected_derivative hg hX i z hz,C.projected_derivative hg hX i z hz,he]
    rfl
  have hk : DifferentiableAt ℂ k z := hn.smooth i z hz
  have hW : DifferentiableAt ℝ W z :=
    ((C.projected hg hX).smooth i z hz).differentiableAt (by simp)
  let c := W z • fderiv ℂ k z 1 + tangentBracket H e (k z) (C.field X.val i z).2
  have hvel (a : ℂ) : (r (a,0)).2 = a • c + d a • k z := by
    have h := C.form_velocity hg hX hn (v := fixedOrbit A p X)
      (w := 0) (sub_zero _) i z hz a
    have he : (r (a,0)).2 = fderiv ℝ (fun u => W u • k u) z a +
        a • tangentBracket H e (k z) (C.field X.val i z).2 := by
      exact (sub_zero (r (a,0)).2).symm.trans h
    have hd := DFunLike.congr_fun (hW.hasFDerivAt.smul
      (hk.restrictScalars ℝ).hasFDerivAt).fderiv a
    change fderiv ℝ (fun u => W u • k u) z a = W z • fderiv ℝ k z a + d a • k z at hd
    rw [he,hd,hk.fderiv_restrictScalars ℝ]
    change W z • fderiv ℂ k z a + d a • k z + _ = _
    have hf : fderiv ℂ k z a = a • fderiv ℂ k z 1 := by rw [← map_smul,smul_eq_mul,mul_one]
    rw [hf,smul_comm (W z) a]
    dsimp only [c]
    rw [smul_add,add_right_comm]
  rw [hvel,hvel,one_smul]
  dsimp only [y]
  rw [hm]
  exact axis_form_parts d c (k z) t

end Coordinates
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
