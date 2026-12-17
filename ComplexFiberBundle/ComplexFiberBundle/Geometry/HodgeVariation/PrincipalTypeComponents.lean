import ComplexFiberBundle.Geometry.HodgeVariation.FixedFrameTensors
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyOrbitDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.ParameterTensorJet
import ComplexFiberBundle.Geometry.HodgeVariation.SemiHarmonicOrbitJets

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S G ν κ η Z F : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- At the identity in a principal frame, the group variable is a
holomorphic parameter of the orbit, for every value of the family
parameter. Hence all the complex structures restrict to multiplication
by i on that axis, and the basic Higgs forms vanish there. -/
theorem axis_vertical {A : Atlas P (ℂ × Z) S G ν} {H : Charts G Z η}
    {e : η} {D : Charts S (Fin 2 → ℝ) κ} {m : ℕ} {U : Set (Fin m → ℂ)}
    {K : ν → (Fin m → ℂ) × (ℂ × Z) → (Fin m → ℂ) →L[ℝ] (ℂ × Z)}
    {J : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z)}
    {Φ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z}
    (pr : Principal A D H) (hg : ComplexSemisimple H e)
    (ha : HolomorphicAction F A H U K J Φ) (hp : PrincipalHiggs A H e U Φ)
    {i : ν} {z : ℂ} (hx : (z,H.c e 1) ∈ (A.c i).target)
    (hf : ∀ᶠ y in 𝓝 (H.c e 1),
      A.c i (A.R ((H.c e).symm y) ((A.c i).symm (z,H.c e 1))) = (z,y))
    {b : Fin m → ℂ} (hb : b ∈ U) (r : Z) :
    J i (b,z,H.c e 1) (0,r) = (0,Complex.I • r) ∧
      Φ i (b,z,H.c e 1) (0,r) = 0 := by
  let k := H.c e 1
  let x := (z,k)
  let p := (A.c i).symm x
  have hi : p ∈ (A.c i).source := (A.c i).map_target hx
  have he : A.c i p = x := (A.c i).right_inv hx
  have hact := ha b hb i i e p 1 hi hg.identityChart (by rw [pr.unit]; exact hi)
  rw [pr.unit,he] at hact
  obtain ⟨C,C',_,_,hhol⟩ := hact
  -- Restrict the joint holomorphic action to the group coordinate.
  -- The assumed local frame identity identifies the resulting orbit.
  let a := fun y : Z => C'.chart (b,z,y)
  have da : DifferentiableAt ℂ a k := by
    have ds : DifferentiableAt ℂ (fun y : Z => (C.chart (b,x),y)) k := by fun_prop
    apply (hhol.comp (f := fun y : Z => (C.chart (b,x),y)) k ds).congr_of_eventuallyEq
    filter_upwards [hf] with y hy
    dsimp only [Function.comp_apply]
    rw [C.chart.left_inv C.mem]
    exact congrArg (fun w => C'.chart (b,w)) hy.symm
  have ds := (hasFDerivAt_const (𝕜 := ℝ) z k).prodMk (hasFDerivAt_id (𝕜 := ℝ) k)
  have dB := (hasFDerivAt_const (𝕜 := ℝ) b k).prodMk ds
  have dc := (C'.smooth.contDiffAt (C'.chart.open_source.mem_nhds C'.mem)).differentiableAt
    (by simp)
  have d := dc.hasFDerivAt.comp (f := fun y : Z => (b,z,y)) k dB
  have de := d.unique (da.hasFDerivAt.restrictScalars ℝ)
  have chain (w : Z) :
      fderiv ℝ C'.chart (b,x) (0,0,w) = fderiv ℂ a k w :=
    DFunLike.congr_fun de w
  constructor
  · have hJ : fderiv ℝ C'.chart (b,x) (0,J i (b,x) (0,r)) =
        Complex.I • fderiv ℝ C'.chart (b,x) (0,0,r) := by
      simpa only [total,smul_zero,map_zero,zero_add] using
        C'.complexStructure _ C'.mem (0,0,r)
    have eq : ((0 : Fin m → ℂ),J i (b,x) (0,r)) = (0,0,Complex.I • r) := by
      apply C'.injective
      rw [hJ,chain,chain]
      exact ((fderiv ℂ a k).map_smul Complex.I r).symm
    exact congrArg Prod.snd eq
  · have hv : infinitesimal A H e i p r = (0,r) := by
      let f := fun y => A.c i (A.R ((H.c e).symm y) p)
      have heq : f =ᶠ[𝓝 k] (fun y => (z,y)) := hf
      change fderiv ℝ f k r = (0,r)
      exact DFunLike.congr_fun (ds.congr_of_eventuallyEq heq).fderiv r
    have hΦ : Φ i (b,x) (infinitesimal A H e i p r) = 0 :=
      (hp b hb i x hx).1 r
    rw [hv] at hΦ
    exact hΦ

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end

noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Reconstruct a real-linear map that vanishes in the group directions
from the complex-linear and conjugate-linear parts on the curve axis. -/
private theorem axis_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : (ℂ × Z) →L[ℝ] E) (d e : E)
    (h₁ : f (1,0) = d + e)
    (hI : f (Complex.I • ((1 : ℂ),(0 : Z))) = Complex.I • d - Complex.I • e)
    (hv : ∀ y : Z, f (0,y) = 0) (a : ℂ) (y : Z) :
    f (a,y) = a • d + (star a) • e := by
  have ha : a.re • ((1 : ℂ),(0 : Z)) + a.im • (Complex.I • ((1 : ℂ),(0 : Z))) +
      (0,y) = (a,y) := by
    apply Prod.ext
    · change a.re • (1 : ℂ) + a.im • (Complex.I • (1 : ℂ)) + 0 = a
      rw [smul_eq_mul,mul_one,Complex.real_smul,Complex.real_smul,mul_one,add_zero,
        Complex.re_add_im]
    · change a.re • (0 : Z) + a.im • (Complex.I • (0 : Z)) + y = y
      simp
  have hs (r : ℝ) (v : E) : r • v = (r : ℂ) • v := by
    rw [show (r : ℂ) = r • (1 : ℂ) by rw [Complex.real_smul,mul_one],smul_one_smul]
  have hstar : star a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    rw [Complex.star_def]
    apply Complex.ext <;> simp
  have hd : a • d = (a.re : ℂ) • d + (a.im : ℂ) • (Complex.I • d) := by
    rw [← mul_smul,← add_smul,Complex.re_add_im]
  have he : (star a) • e = (a.re : ℂ) • e - (a.im : ℂ) • (Complex.I • e) := by
    rw [hstar,sub_smul,mul_smul]
  rw [← ha,map_add,map_add,map_smul,map_smul,hv,add_zero,h₁,hI,hs,hs,hd,he,
    smul_add,smul_sub]
  abel

/-- The linearized identities for J² and ΦJ determine the conjugate-linear
parts of the two velocities along the curve. -/
theorem variation_type (A : (ℂ × Z) →L[ℝ] (ℂ × Z)) (p : (ℂ × Z) →L[ℝ] Z)
    (h : Z) (hA : ∀ x, A (Complex.I • x) = -(Complex.I • A x))
    (hp : ∀ x, p (Complex.I • x) + (A x).1 • h = Complex.I • p x)
    (hv : ∀ y : Z, A (0,y) = 0 ∧ p (0,y) = 0) (a : ℂ) (y : Z) :
    A (a,y) = (star a) • A (1,0) ∧
    p (a,y) = a • (p (1,0) - (A (1,0)).1 • ((2 * Complex.I)⁻¹ • h)) +
      (star a) • ((A (1,0)).1 • ((2 * Complex.I)⁻¹ • h)) := by
  constructor
  · have hv' := axis_parts A 0 (A (1,0)) (zero_add _).symm
      (by rw [hA,smul_zero,zero_sub]) (fun t => (hv t).1) a y
    simpa only [smul_zero,zero_add] using hv'
  · let m := (A (1,0)).1
    let t := m • ((2 * Complex.I)⁻¹ • h)
    have hn : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have ht : m • h = Complex.I • t + Complex.I • t := by
      rw [← add_smul,← two_mul]
      dsimp only [t]
      have hc : (2 * Complex.I) • ((2 * Complex.I)⁻¹ • h) = h := by
        rw [smul_smul,mul_inv_cancel₀ hn,one_smul]
      rw [smul_comm (2 * Complex.I) m,hc]
    refine axis_parts p (p (1,0) - t) t (sub_add_cancel _ _).symm ?_ (fun u => (hv u).2) a y
    have hI : p (Complex.I • ((1 : ℂ),(0 : Z))) = Complex.I • p (1,0) - m • h :=
      eq_sub_of_add_eq (hp (1,0))
    rw [hI,ht,smul_sub]
    abel

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end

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


/-- On each unit section group coordinates are the coordinates of the
actual right action in the identity chart. -/
def UnitFrames : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∀ᶠ y in 𝓝 (H.c e 1),
    A.c (C.idx i) (A.R ((H.c e).symm y) ((A.c (C.idx i)).symm (axis H e z))) = (z,y)

variable (hf : C.UnitFrames)

def readJ (R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z))
    (b v : Fin m → ℂ) (i : ι) (z : ℂ) :=
  variation (R (C.idx i)) b v (axis H e z) (1,0)

def correction (P : HiggsData J)
    (R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z))
    (b v : Fin m → ℂ) (i : ι) (z : ℂ) :=
  (C.readJ R b v i z).1 • ((2 * Complex.I)⁻¹ • C.coefficient P i z)

def readΦ (P : HiggsData J)
    (R : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] (ℂ × Z))
    (θ : ν → (Fin m → ℂ) × (ℂ × Z) → (ℂ × Z) →L[ℝ] Z)
    (b v : Fin m → ℂ) (i : ι) (z : ℂ) :=
  variation (θ (C.idx i)) b v (axis H e z) (1,0) - C.correction P R b v i z

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include pr hg h ha hp hb hf in
theorem vertical_zero (v : Fin m → ℂ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (y : Z) :
    variation (R (C.idx i)) b v (axis H e z) (0,y) = 0 ∧
    variation (θ (C.idx i)) b v (axis H e z) (0,y) = 0 := by
  have sm := h.smooth b hb _ _ (C.mem i z hz)
  have d := (along_parameter (sm.2.1.differentiableAt (by simp)) v).clm_apply
    (hasDerivAt_const (0 : ℝ) ((0 : ℂ),y))
  have f := (along_parameter (sm.2.2.differentiableAt (by simp)) v).clm_apply
    (hasDerivAt_const (0 : ℝ) ((0 : ℂ),y))
  simp only [map_zero,add_zero] at d f
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), line b v t ∈ U := by
    apply (along b v).continuousAt.eventually
    rw [line_zero]
    exact h.op.eventually_mem hb
  have hv := fun t ht => axis_vertical pr hg ha hp (C.mem i z hz) (hf i z hz)
    (b := line b v t) ht y
  exact ⟨d.unique ((hasDerivAt_const (0 : ℝ) ((0 : ℂ),Complex.I • y)).congr_of_eventuallyEq
      (he.mono fun t ht => (hv t ht).1)),
    f.unique ((hasDerivAt_const (0 : ℝ) (0 : Z)).congr_of_eventuallyEq
      (he.mono fun t ht => (hv t ht).2))⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include pr hg h ha hp hb hn hf in
theorem components (v : Fin m → ℂ) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (a : ℂ) (y : Z) :
    variation (R (C.idx i)) b v (axis H e z) (a,y) =
        (star a) • C.readJ R b v i z ∧
      variation (θ (C.idx i)) b v (axis H e z) (a,y) =
        a • C.readΦ P R θ b v i z + (star a) • C.correction P R b v i z := by
  have hr (u : ℂ × Z) : R (C.idx i) (b,axis H e z) u = Complex.I • u :=
    (hn.complex i z hz).self_of_nhds u
  have hθ (u : ℂ × Z) : θ (C.idx i) (b,axis H e z) u = u.1 • C.coefficient P i z := by
    have hx := (hn.form i z hz).self_of_nhds u
    simp only [axis,(H.c e).left_inv hg.identityChart,inv_one,hg.adjoint_unit] at hx
    exact hx
  have he (u : ℂ × Z) := linearized_type h hb (C.mem i z hz) v u
  apply variation_type _ _ (C.coefficient P i z) _ _ (C.vertical_zero pr hg h ha hp hb hf v i z hz)
  · intro u
    simpa only [hr] using (he u).1
  · intro u
    simpa only [hr,hθ] using (he u).2

end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
