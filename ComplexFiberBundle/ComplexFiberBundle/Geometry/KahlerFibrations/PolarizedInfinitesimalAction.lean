import ComplexFiberBundle.Geometry.KahlerFibrations.CompactActionVelocities
import ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

noncomputable section
open Filter Set Topology
open scoped ContDiff Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle
open ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
open ComplexFiberBundle.Geometry.KahlerFibrations.Matsushima
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {L : LineAtlas n Y ι} {om : Forms n Y}
  {K J : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [Group J] [TopologicalSpace J]
  [IsTopologicalGroup J] [ChartedSpace K J] [LieGroup 𝓘(ℝ,K) ∞ J]
  {rhoK : K →ₗ[ℝ] holFields (Coord n) Y}

open ComplexFiberBundle.Algebra.LieGroups.RealCenter (realFrame)
local notation "Z" => Coord n

variable (A : CompactAction L om (realFrame K J) rhoK)

theorem stabilizes (k : J) : Stabilizes L om (A.act k) :=
  (A.image _).mpr ⟨k,fun _ => rfl⟩

private lemma observe_reg (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    DifferentiableAt ℝ (fun z => reader c ((A.act ((realFrame K J).pt z)).e (c.param x))) 0 :=
  ((A.regular c c x hx ⟨x,hx,rfl⟩).comp (f := fun z => (z,x)) (0:K)
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

private lemma near_chart (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    ∀ᶠ z in 𝓝 0, (A.act ((realFrame K J).pt z)).e (c.param x) ∈ chartSet c := by
  have hf : Continuous (fun q => (A.act q).e (c.param x)) :=
    A.cont.comp (continuous_id.prodMk continuous_const)
  have ht := (hf.tendsto 1).comp (realFrame K J).pt_lim
  rw [A.one] at ht
  exact ht.eventually (c.openImage.mem_nhds ⟨x,hx,rfl⟩)

private lemma in_chart {E D X R : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace R] [ChartedSpace D R]
    {g : X → R} {y : X} {M : E →L[ℝ] D}
    (hc : ContinuousAt g y)
    (hd : HasFDerivAt (fun z => chartAt D (g y) (g ((chartAt E y).symm z))) M
      (chartAt E y y)) : tangentD ℝ E D g y = M := by
  have hh : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,D) g y M := by
    refine ⟨hc,?_⟩
    change HasFDerivWithinAt
      (fun z => chartAt D (g y) (g ((chartAt E y).symm z))) M
      (Set.range (@id E)) (chartAt E y y)
    exact hd.hasFDerivWithinAt
  exact hh.mfderiv

omit [BorelSpace Y] in
private lemma param_derivative (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    HasFDerivAt (fun z => chartAt Z (c.param x) (c.param z))
      (tangentD ℝ Z Z c.param x) x := by
  have d := (c.hol x hx).hasMFDerivAt.2
  change HasFDerivWithinAt
    (fun z => chartAt Z (c.param x) (c.param z)) (tangentD ℂ Z Z c.param x)
    (Set.range (@id Z)) x at d
  rw [Set.range_id,hasFDerivWithinAt_univ] at d
  have hd := d.restrictScalars ℝ
  have he : tangentD ℝ Z Z c.param x = (tangentD ℂ Z Z c.param x).restrictScalars ℝ :=
    in_chart (E := Z) (D := Z) (g := c.param) (c.hol x hx).continuousAt hd
  rw [he]
  exact hd

private lemma orbit_tangent (a : K) (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    tangentD ℝ Z Z c.param x (patchField (rhoK a) c x) =
      tangentD ℝ K Z (fun k => (A.act k).e (c.param x)) 1 a := by
  let g := fun k => (A.act k).e (c.param x)
  let u := fun z => reader c (g ((realFrame K J).pt z))
  let j := chartAt K (1:J)
  let b := j 1
  have h0 : g 1 = c.param x := A.one _
  have hu : u 0 = x := by rw [show u 0 = reader c (g ((realFrame K J).pt 0)) from rfl,(realFrame K J).pt_zero,h0,read_param_c c hx]
  have hcont : Continuous g := A.cont.comp (continuous_id.prodMk continuous_const)
  have hd : HasFDerivAt (fun z => chartAt Z (g 1) (g ((realFrame K J).pt z)))
      ((tangentD ℝ Z Z c.param x).comp (fderiv ℝ u 0)) 0 := by
    have hp := param_derivative c x hx
    have hp' : HasFDerivAt (fun z => chartAt Z (c.param x) (c.param z))
        (tangentD ℝ Z Z c.param x) (u 0) := by rw [hu]; exact hp
    rw [h0]
    apply (hp'.comp 0 (observe_reg A c x hx).hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [near_chart A c x hx] with z hz
    exact congrArg (chartAt Z (c.param x)) (readSpec c hz).2.1.symm
  have ht : HasFDerivAt (fun z => z-b) (ContinuousLinearMap.id ℝ K) b :=
    (hasFDerivAt_id (𝕜 := ℝ) b).sub_const b
  have hd' : HasFDerivAt (fun z => chartAt Z (g 1) (g ((realFrame K J).pt z)))
      ((tangentD ℝ Z Z c.param x).comp (fderiv ℝ u 0)) (b-b) := by
    rwa [sub_self]
  have he : tangentD ℝ K Z g 1 = (tangentD ℝ Z Z c.param x).comp (fderiv ℝ u 0) := by
    apply in_chart hcont.continuousAt
    have hh := hd'.comp (f := fun z => z-b) b ht
    refine hh.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    change chartAt Z (g 1) (g (j.symm z)) = chartAt Z (g 1) (g (j.symm (z-b+b)))
    rw [sub_add_cancel]
  rw [← A.tangent c x hx]
  exact (DFunLike.congr_fun he a).symm

private lemma conjugation_derivative (k : J) :
    HasFDerivAt (fun z => (realFrame K J).read (k⁻¹ * (realFrame K J).pt z * k))
      (tangentD ℝ K K (fun t : J => k⁻¹ * t * k) 1) 0 := by
  let g := fun t : J => k⁻¹ * t * k
  let j := chartAt K (1 : J)
  have h0 : g 1 = 1 := by simp [g]
  have hs : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,K) ∞ g :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have hd := ((hs 1).mdifferentiableAt (by simp)).hasMFDerivAt.2
  change HasFDerivWithinAt
    (fun z => chartAt K (g 1) (g (j.symm z))) (tangentD ℝ K K g 1)
    (Set.range (@id K)) (j 1) at hd
  rw [Set.range_id,hasFDerivWithinAt_univ,h0] at hd
  have ht : HasFDerivAt (fun z => z+j 1) (ContinuousLinearMap.id ℝ K) 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0:K)).add_const (j 1)
  have hf : HasFDerivAt (fun z => j (g (j.symm z))) (tangentD ℝ K K g 1) (0+j 1) := by
    rw [zero_add]
    exact hd
  exact (hf.comp (f := fun z => z+j 1) 0 ht).sub_const (j 1)

private lemma moved_reader (k p : J) (c : Patch n Y) (x : Z)
    (h : (A.act p).e ((A.act k).e (c.param x)) ∈ chartSet (move (A.act k) c)) :
    reader (move (A.act k) c) ((A.act p).e ((A.act k).e (c.param x))) =
      reader c ((A.act (k⁻¹ * p * k)).e (c.param x)) := by
  let y := (A.act p).e ((A.act k).e (c.param x))
  let w := reader (move (A.act k) c) y
  have hw : (A.act k).e (c.param w) = y := (readSpec (move (A.act k) c) h).2.1
  have hz : (A.act (k⁻¹ * p * k)).e (c.param x) = c.param w := by
    rw [A.mul,A.mul]
    change (A.act k⁻¹).e y = c.param w
    rw [← hw,← A.mul,inv_mul_cancel,A.one]
  rw [hz]
  exact (read_param_c c (readSpec (move (A.act k) c) h).1).symm

private lemma patch_ad (k : J) (a : K) (c : Patch n Y) (x : Z) (hx : x ∈ c.dom) :
    patchField (rhoK a) (move (A.act k) c) x =
      patchField (rhoK (tangentD ℝ K K (fun t : J => k⁻¹ * t * k) 1 a)) c x := by
  let U := fun z => reader c ((A.act ((realFrame K J).pt z)).e (c.param x))
  let g := fun z => k⁻¹ * (realFrame K J).pt z * k
  let d := move (A.act k) c
  let T := fun z => (realFrame K J).read (g z)
  have h0 : T 0 = 0 := by
    unfold T g
    rw [(realFrame K J).pt_zero,mul_one,inv_mul_cancel,(realFrame K J).read_one]
  have ht : Tendsto g (𝓝 0) (𝓝 1) := by
    simpa only [mul_one,inv_mul_cancel] using ((realFrame K J).pt_lim.const_mul k⁻¹).mul_const k
  have he : (fun z => reader d ((A.act ((realFrame K J).pt z)).e (d.param x))) =ᶠ[𝓝 0] U ∘ T := by
    filter_upwards [near_chart A d x hx,ht.eventually (realFrame K J).pt_read] with z hz hg
    change reader d ((A.act ((realFrame K J).pt z)).e (d.param x)) =
      reader c ((A.act ((realFrame K J).pt ((realFrame K J).read (g z)))).e (c.param x))
    rw [show (realFrame K J).pt ((realFrame K J).read (g z)) = g z from hg]
    exact moved_reader A k ((realFrame K J).pt z) c x hz
  have hu : HasFDerivAt U (fderiv ℝ U 0) (T 0) := by
    rw [h0]
    exact (observe_reg A c x hx).hasFDerivAt
  have hh := hu.comp (f := T) 0 (conjugation_derivative (K := K) k)
  rw [← A.tangent d x hx,he.fderiv_eq]
  change fderiv ℝ (U ∘ T) 0 a = _
  rw [show fderiv ℝ (U ∘ T) 0 = _ from hh.fderiv,ContinuousLinearMap.comp_apply]
  exact A.tangent c x hx _

variable [FiniteDimensional ℝ K] [IsManifold 𝓘(ℂ, Coord n) ∞ Y]
  [T2Space Y] [CompactSpace Y]

/-- The infinitesimal action lands in Hamiltonian fields. Its tangent
vectors are those of the actual orbits and its pullback transforms by
the differential of inverse conjugation. -/
theorem polarizedInfinitesimalAction (ho : Kahler om) (hL : InChernClass L om) :
    ∃ R : K →ₗ[ℝ] hamiltonians om,
      (∀ a (c : Patch n Y) x, x ∈ c.dom →
        tangentD ℝ Z Z c.param x (patchField (R a).val c x) =
          tangentD ℝ K Z (fun k => (A.act k).e (c.param x)) 1 a) ∧
      (∀ k a, inverseAdjoint (A.act k) (stabilizes A k).1 (R a) =
        R (tangentD ℝ K K (fun t : J => k⁻¹ * t * k) 1 a)) ∧
      ∀ a, (R a).val = rhoK a := by
  have hm (a : K) : rhoK a ∈ hamiltonians om :=
    (mem_hamiltonians _).mpr ((infinitesimal_iff ho hL _).mp (A.generated a))
  let R := rhoK.codRestrict (hamiltonians om) hm
  refine ⟨R,orbit_tangent A,?_,fun _ => rfl⟩
  intro k a
  apply Subtype.ext
  change pullField (A.act k) (rhoK a) = rhoK _
  apply patch_ext
  intro c x hx
  rw [pullField_patch _ _ c x hx]
  exact patch_ad A k a c x hx

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedDescent
end
