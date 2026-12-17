import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalTypeComponents
import ComplexFiberBundle.Geometry.HodgeVariation.ExteriorHiggsJet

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
    (hb : b ∈ U) (hn : C.Normal P (fixedTensorAt R θ b))


variable (hf : C.UnitFrames)

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include h hb in
theorem readJ_smooth (v : Fin m → ℂ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (C.readJ R b v i) z := by
  have hd : ContDiffAt ℝ ∞ (axis H e) z := contDiffAt_id.prodMk contDiffAt_const
  have hs := (h.smooth b hb _ _ (C.mem i z hz)).2.1
  exact ((variation_diff hs v).1.comp z hd).clm_apply contDiffAt_const

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include hg h hb hn in
theorem coefficient_smooth (v : Fin m → ℂ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (C.correction P R b v i) z ∧
    ContDiffAt ℝ ∞ (C.readΦ P R θ b v i) z := by
  have hd : ContDiffAt ℝ ∞ (axis H e) z := contDiffAt_id.prodMk contDiffAt_const
  have hs := (h.smooth b hb _ _ (C.mem i z hz)).2.2
  have hk : ContDiffAt ℝ ∞ (C.coefficient P i) z := by
    have he : C.coefficient P i =ᶠ[𝓝 z] fun u =>
        θ (C.idx i) (b,axis H e u) (1,0) := by
      filter_upwards [(j.e i).open_target.eventually_mem hz] with u hu
      have hu' := (hn.form i u hu).self_of_nhds (1,0)
      simp only [axis,(H.c e).left_inv (show 1 ∈ (H.c e).source from hg.identityChart),
        inv_one,hg.adjoint_unit,one_smul] at hu'
      exact hu'.symm
    exact ((hs.comp z (contDiffAt_const.prodMk hd)).clm_apply
      contDiffAt_const).congr_of_eventuallyEq he
  have hc : ContDiffAt ℝ ∞ (C.correction P R b v i) z :=
    (C.readJ_smooth h hb v i z hz).fst.smul (contDiffAt_const.smul hk)
  exact ⟨hc,(((variation_diff hs v).1.comp z hd).clm_apply contDiffAt_const).sub hc⟩

omit [FiniteDimensional ℂ L] in
include hg h hb hn in
theorem axis_exterior (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (u : ℂ × Z) :
    exterior (θ (C.idx i)) b (axis H e z) u (1,0) =
      tangentBracket H e (C.coefficient P i z) u.2 := by
  let k := C.coefficient P i
  have dk : DifferentiableAt ℂ k z := hn.smooth i z hz
  have hh (s r : ℂ × Z) :
      fderiv ℝ (θ (C.idx i)) (b,axis H e z) (0,s) r =
      r.1 • (fderiv ℝ k z s.1 + tangentBracket H e (k z) s.2) := by
    have hd := (h.smooth b hb _ _ (C.mem i z hz)).2.2.differentiableAt (by simp)
    rw [← fiberDerivative hd]
    exact C.form_derivative hg hn i z hz s r
  have hz' : tangentBracket H e (k z) 0 = 0 := by
    apply C.τ.injective
    rw [C.bracket,map_zero,lie_zero]
  have hk : fderiv ℝ k z u.1 = u.1 • fderiv ℝ k z 1 := by
    rw [dk.fderiv_restrictScalars ℝ]
    change fderiv ℂ k z u.1 = u.1 • fderiv ℂ k z 1
    rw [← map_smul,smul_eq_mul,mul_one]
  change _ = tangentBracket H e (k z) u.2
  unfold exterior
  rw [hh,hh]
  dsimp only
  rw [hz',add_zero,one_smul,hk,add_comm,add_sub_cancel_right]

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include pr hg h ha hp hb hn hf in
theorem component_derivative (v : Fin m → ℂ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (s t : ℂ) :
    fderiv ℝ (variation (θ (C.idx i)) b v) (axis H e z) (s,0) (t,0) =
      t • fderiv ℝ (C.readΦ P R θ b v i) z s +
        (star t) • fderiv ℝ (C.correction P R b v i) z s := by
  have dh := (variation_diff (h.smooth b hb _ _ (C.mem i z hz)).2.2 v).1
  have ds := (along z s).prodMk (hasDerivAt_const (0 : ℝ) (H.c e 1))
  have dl := (dh.differentiableAt (by simp)).hasFDerivAt
  rw [← line_zero z s] at dl
  have left := (dl.comp_hasDerivAt 0 ds).clm_apply
    (hasDerivAt_const (0 : ℝ) (t,(0 : Z)))
  simp only [line_zero,map_zero,add_zero] at left
  obtain ⟨hc,hp'⟩ := C.coefficient_smooth hg h hb hn v i z hz
  have right := ((dline (hp'.differentiableAt (by simp)) s).const_smul t).add
    ((dline (hc.differentiableAt (by simp)) s).const_smul (star t))
  apply left.unique
  apply right.congr_of_eventuallyEq
  have hy := (along z s).continuousAt
  rw [ContinuousAt,line_zero] at hy
  filter_upwards [hy.eventually ((j.e i).open_target.eventually_mem hz)] with u hu
  exact (C.components pr hg h ha hp hb hn hf v i _ hu t 0).2

omit [FiniteDimensional ℂ L] in
include pr hg h ha hp hb hn hf in
theorem coefficient_equation (v : Fin m → ℂ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    let dp := fderiv ℝ (C.readΦ P R θ b v i) z
    let dc := fderiv ℝ (C.correction P R b v i) z
    dp Complex.I - Complex.I • dp 1 +
      (dc Complex.I + Complex.I • dc 1) +
      tangentBracket H e (C.coefficient P i z) (C.readJ R b v i z).2 = 0 := by
  intro dp dc
  have hh := linearized_exterior h hb (C.mem i z hz) v (1,0)
  have hi : R (C.idx i) (b,axis H e z) (1,0) = (Complex.I,0) := by
    have ht := (hn.complex i z hz).self_of_nhds (1,0)
    change R (C.idx i) (b,axis H e z) (1,0) = Complex.I • ((1 : ℂ),(0 : Z)) at ht
    rw [ht]
    simp
  dsimp only at hh
  rw [hi,C.axis_exterior hg h hb hn i z hz,C.component_derivative pr hg h ha hp hb hn hf v i z hz,
    C.component_derivative pr hg h ha hp hb hn hf v i z hz,star_one,one_smul,one_smul,
    Complex.star_def,Complex.conj_I,neg_smul] at hh
  change dp Complex.I + dc Complex.I - (Complex.I • dp 1 + -(Complex.I • dc 1)) +
    tangentBracket H e (C.coefficient P i z) (C.readJ R b v i z).2 = 0 at hh
  rw [← hh]
  abel

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
