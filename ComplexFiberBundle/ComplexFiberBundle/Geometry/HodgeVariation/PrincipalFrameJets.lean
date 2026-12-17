import ComplexFiberBundle.Geometry.HodgeVariation.OppositeBaseHarmonicAverage
import ComplexFiberBundle.Geometry.HodgeVariation.JointRealHolomorphic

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


/-- The coordinate of a point in the group chart centered at the identity.
The center in the model space need not be the origin. -/
def axis (H : Charts G Z η) (e : η) (z : ℂ) := (z,H.c e 1)

/-- In a change from chart k to chart i based at x, recenter the k-chart
by the fixed right translation g⁻¹. This allows both source and target
group coordinates to be evaluated at the identity. -/
def switchChart (A : Atlas Q (ℂ × Z) S G ν) (i k : ν) (g : G) :=
  A.c i ∘ (A.c (A.tr k g⁻¹)).symm

/-- The chosen real atlas contains the ordinary holomorphic principal
product charts. On overlaps the adjoint action and the right logarithmic
derivative of the transition are the prescribed adjoint frames and jet. -/
structure Coordinates (A : Atlas Q (ℂ × Z) S G ν) (H : Charts G Z η) (e : η)
    (D : PrincipalJet J) where
  idx : ι → ν
  τ : Z ≃ₗ[ℂ] L
  bracket : ∀ a b, τ (tangentBracket H e a b) = ⁅τ a,τ b⁆
  mem : ∀ i z, z ∈ (j.e i).target → axis H e z ∈ (A.c (idx i)).target
  overlap : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
    ∃ u : ℂ → G,
    let g := u (j.e i x)
    let q := axis H e (j.e k x)
    ((A.c (A.tr (idx k) g⁻¹)).symm q) ∈ (A.c (idx i)).source ∧
    (∀ v, τ (adjointAt H e g v) = J.g i k x (τ v)) ∧
    HasDerivAt (fun y => H.c e (u y * g⁻¹)) (τ.symm (D.delta i k x)) (j.e i x) ∧
    ∀ᶠ p in 𝓝 q,
      let z := j.e i ((j.e k).symm p.1)
      switchChart A (idx i) (idx k) g p = (z,H.c e (u z * (H.c e).symm p.2 * g⁻¹))

namespace Coordinates

variable (C : Coordinates A H e D) (hg : ComplexSemisimple H e)
    {X : ν → ℂ × Z → ℂ × Z} (hX : Field A X)

def field (X : ν → ℂ × Z → ℂ × Z) (i : ι) (z : ℂ) :=
  X (C.idx i) (axis H e z)

def origin (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : (A.c (C.idx i)).target :=
  ⟨axis H e z,C.mem i z hz⟩

omit [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
theorem field_smooth (hX : Field A X) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (C.field X i) z := by
  have hd : ContDiffAt ℝ ∞ (axis H e) z := contDiffAt_id.prodMk contDiffAt_const
  exact ((hX.smooth (C.idx i)).contDiffAt
    ((A.c _).open_target.mem_nhds (C.mem i z hz))).comp z hd

omit [FiniteDimensional ℂ Z] [FiniteDimensional ℂ L] in
include hg hX in
theorem field_change (i k : ι) (x : S) (hi : x ∈ (j.e i).source)
    (hk : x ∈ (j.e k).source) :
    let U := C.field X k (j.e k x)
    let V := C.field X i (j.e i x)
    j.jac k i x * U.1 = V.1 ∧
      C.τ V.2 = J.g i k x (C.τ U.2) + V.1 • D.delta i k x := by
  intro U V
  obtain ⟨u,hm,ha,hd,he⟩ := C.overlap i k x hi hk
  let g := u (j.e i x)
  let q := axis H e (j.e k x)
  let f := switchChart A (C.idx i) (C.idx k) g
  let y := H.c e 1
  let w := fun z => j.e i ((j.e k).symm z)
  have hw : w (j.e k x) = j.e i x := by simp only [w,(j.e k).left_inv hk]
  have hy : (H.c e).symm y = 1 := (H.c e).left_inv hg.identityChart
  have hq := C.mem k _ ((j.e k).map_source hk)
  have ht : q ∈ (A.c (A.tr (C.idx k) g⁻¹)).target := by rw [A.tr_target]; exact hq
  have h0 : f q = axis H e (j.e i x) := by
    have h := he.self_of_nhds
    change f q = (w (j.e k x),H.c e (u (w (j.e k x)) * (H.c e).symm y * g⁻¹)) at h
    rw [hw,hy,mul_one,show u (j.e i x) = g from rfl,mul_inv_cancel] at h
    exact h
  have hf : DifferentiableAt ℝ f q :=
    (A.change _ _ q ht hm).differentiableAt (by simp)
  have hvel : fderiv ℝ f q U = V := by
    have hn := hX.natural _ _ q ht hm
    rw [hX.inv _ _ _ hq] at hn
    change fderiv ℝ f q U = X (C.idx i) (f q) at hn
    rw [h0] at hn
    exact hn
  have hu : fderiv ℝ f q (U.1,0) =
      (j.jac k i x * U.1,(j.jac k i x * U.1) • C.τ.symm (D.delta i k x)) := by
    have dz : HasDerivAt w (j.jac k i x) (j.e k x) :=
      (j.compatible k i x hk hi).hasDerivAt
    change HasDerivAt (fun z => H.c e (u z * g⁻¹)) (C.τ.symm (D.delta i k x)) (j.e i x) at hd
    rw [← hw] at hd
    let a := fun z : ℂ => (z,y)
    have da := ((hasFDerivAt_id (𝕜 := ℝ) (j.e k x)).prodMk (hasFDerivAt_const y (j.e k x)))
    have dd := (dz.prodMk (hd.scomp (j.e k x) dz)).hasFDerivAt.restrictScalars ℝ
    have hs : f ∘ a =ᶠ[𝓝 (j.e k x)] fun z => (w z,H.c e (u (w z) * g⁻¹)) := by
      have ac : ContinuousAt a (j.e k x) := continuousAt_id.prodMk_nhds continuousAt_const
      filter_upwards [ac.eventually he] with z hz
      change f (a z) = (w z,H.c e (u (w z) * (H.c e).symm y * g⁻¹)) at hz
      rw [hy,mul_one] at hz
      exact hz
    have hdd := (hf.hasFDerivAt.comp (f := a) (j.e k x) da).unique (dd.congr_of_eventuallyEq hs)
    have hh := DFunLike.congr_fun hdd U.1
    change fderiv ℝ f q (U.1,0) = (U.1 * j.jac k i x,U.1 • j.jac k i x • C.τ.symm (D.delta i k x)) at hh
    rw [smul_smul,mul_comm U.1] at hh
    exact hh
  have hr : fderiv ℝ f q (0,U.2) = (0,adjointAt H e g U.2) := by
    let a := fun v : Z => (j.e k x,v)
    have da := (hasFDerivAt_const (𝕜 := ℝ) (j.e k x) y).prodMk (hasFDerivAt_id y)
    have dd := ((hasFDerivAt_const (𝕜 := ℝ) (j.e i x) y).prodMk
      ((hg.conjugate_derivative g).restrictScalars ℝ))
    have hs : f ∘ a =ᶠ[𝓝 y] fun v => (j.e i x,conjugateChart H e g v) := by
      have ac : ContinuousAt a y := continuousAt_const.prodMk_nhds continuousAt_id
      filter_upwards [ac.eventually he] with v hv
      change f (a v) = (w (j.e k x),H.c e (u (w (j.e k x)) * (H.c e).symm v * g⁻¹)) at hv
      rw [hw] at hv
      exact hv
    exact DFunLike.congr_fun ((hf.hasFDerivAt.comp (f := a) y da).unique
      (dd.congr_of_eventuallyEq hs)) U.2
  have hs : fderiv ℝ f q (U.1,0) + fderiv ℝ f q (0,U.2) = V := by
    rw [← map_add]
    simpa using hvel
  rw [hu,hr] at hs
  have h₁ : j.jac k i x * U.1 = V.1 := by simpa using congrArg Prod.fst hs
  have h₂ : V.1 • C.τ.symm (D.delta i k x) + adjointAt H e g U.2 = V.2 := by
    rw [h₁] at hs
    exact congrArg Prod.snd hs
  refine ⟨h₁,?_⟩
  rw [← h₂,map_add,map_smul,LinearEquiv.apply_symm_apply,ha,add_comm]
end Coordinates

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.FramedJet
end
