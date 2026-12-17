import ComplexFiberBundle.Geometry.HodgeVariation.TwistedSimpsonPullback
import ComplexFiberBundle.Geometry.Energy.EnergyLeviCoordinateChange

noncomputable section

open Filter
open scoped Topology ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
    {x : D.total.carrier}
    {M N W V : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- First derivative of the marked character coordinate and the
energy in a marked product centered at the comparison point. The
dimension of the marked base need not equal the relative base. -/
structure CharacterChart (D : HiggsMorphisms.Object S)
    (M W : Type*) [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  rate : D.total.model →ₗ[ℝ] W
  energy : M × W → ℝ
  baseI : M →L[ℝ] M
  fiberA : W → W →L[ℝ] W
  smoothE : ContDiffAt ℝ 2 energy (0,0)
  smoothA : DifferentiableAt ℝ fiberA 0

namespace CharacterChart

variable (k : CharacterChart D M W) (l : CharacterChart D N V)

def form (v w : W) : ℝ :=
  energyLeviTwoForm k.energy k.baseI k.fiberA (0,0) (0,v) (0,w)

/-- A change of marking in flat product coordinates acts on character
coordinates alone. For the energy one only needs agreement on the
central fiber. -/
structure Change where
  map : W → V
  zero : map 0 = 0
  smooth : ContDiffAt ℝ 2 map 0
  tangent : ∀ v, l.rate v = fderiv ℝ map 0 (k.rate v)
  complex : ∀ᶠ w in 𝓝 0, ∀ v,
    fderiv ℝ map w (k.fiberA w v) = l.fiberA (map w) (fderiv ℝ map w v)
  energy : ∀ᶠ w in 𝓝 0, k.energy (0,w) = l.energy (0,map w)

structure Reads (r : NativeReconstruction D x) : Prop where
  stationary : ∀ μ : S.model, k.rate (r.gm.val μ) = 0
  rotation : ∀ v, k.rate (r.A v).val = k.fiberA 0 (k.rate v.val)
  metric : ∀ v w, r.metric v w = k.form (k.rate v.val) (k.rate (r.A w).val)

variable {k l}

theorem fiber_change {E : M × W → ℝ} {F : N × V → ℝ}
    {I : M →L[ℝ] M} {J : N →L[ℝ] N}
    {A : W → W →L[ℝ] W} {B : V → V →L[ℝ] V}
    (hF : ContDiffAt ℝ 2 F (0,0)) (hB : DifferentiableAt ℝ B 0)
    {g : W → V} (hg : ContDiffAt ℝ 2 g 0) (h0 : g 0 = 0)
    (he : ∀ᶠ z in 𝓝 ((0:M),(0:W)), E z = F (0,g z.2))
    (hc : ∀ᶠ w in 𝓝 0, ∀ v, fderiv ℝ g w (A w v) = B (g w) (fderiv ℝ g w v))
    (v w : W) :
    energyLeviTwoForm E I A (0,0) (0,v) (0,w) =
      energyLeviTwoForm F J B (0,0) (0,fderiv ℝ g 0 v) (0,fderiv ℝ g 0 w) := by
  let G : M × W → N × V := fun z => (0,g z.2)
  have hG : ContDiffAt ℝ 2 G (0,0) :=
    contDiffAt_const.prodMk (hg.comp (0,0) contDiffAt_snd)
  have hG₀ : G (0,0) = (0,0) := Prod.ext rfl h0
  have hd (z : M × W) (dz : DifferentiableAt ℝ g z.2) (b : M × W) :
      fderiv ℝ G z b = (0,fderiv ℝ g z.2 b.2) := by
    have eq : HasFDerivAt G
        ((0 : M × W →L[ℝ] N).prod
          ((fderiv ℝ g z.2).comp (ContinuousLinearMap.snd ℝ M W))) z :=
      (hasFDerivAt_const (0 : N) z).prodMk
        (dz.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ M W).hasFDerivAt)
    rw [eq.fderiv]
    rfl
  have hol : ∀ᶠ z in 𝓝 ((0:M),(0:W)), ∀ b, fderiv ℝ G z ((I.prodMap (A z.2)) b) =
      (J.prodMap (B (G z).2)) (fderiv ℝ G z b) := by
    have ht : Tendsto Prod.snd (𝓝 ((0:M),(0:W))) (𝓝 0) := continuousAt_snd
    filter_upwards [ht.eventually hc,ht.eventually (hg.eventually (by norm_num))]
      with z hz hzg b
    have dz := hzg.differentiableAt (by norm_num)
    rw [hd z dz,hd z dz]
    exact Prod.ext (map_zero J).symm (hz b.2)
  have h1 : ContDiffAt ℝ 2 F (G (0,0)) := hG₀.symm ▸ hF
  have h2 : DifferentiableAt ℝ B (G (0,0)).2 := by rw [hG₀]; exact hB
  have dz := hg.differentiableAt (by norm_num)
  have ht := energyLeviTwoForm_changeCoordinates (p := ((0:M),(0:W))) (E₁ := E)
    I A J B hG h1 h2 he hol (0,v) (0,w)
  rw [hG₀,hd _ dz,hd _ dz] at ht
  exact ht

theorem Change.form (c : k.Change l) (v w : W) :
    k.form v w = l.form (fderiv ℝ c.map 0 v) (fderiv ℝ c.map 0 w) := by
  let E : M × W → ℝ := fun z => k.energy (0,z.2)
  have hs : ContDiffAt ℝ 2 (fun w : W => w) 0 := contDiffAt_id
  have hc : ∀ᶠ w in 𝓝 0, ∀ v,
      fderiv ℝ (fun w : W => w) w (k.fiberA w v) =
        k.fiberA w (fderiv ℝ (fun w : W => w) w v) :=
    Eventually.of_forall fun w v => by simp
  have h₁ := fiber_change (E := E) (I := k.baseI) (J := k.baseI) (A := k.fiberA)
    k.smoothE k.smoothA hs rfl (Eventually.of_forall fun z => rfl) hc v w
  have ht : Tendsto Prod.snd (𝓝 ((0:M),(0:W))) (𝓝 0) := continuousAt_snd
  have h₂ := fiber_change (E := E) (I := k.baseI) (J := l.baseI) (A := k.fiberA)
    l.smoothE l.smoothA c.smooth c.zero (ht.eventually c.energy) c.complex v w
  unfold CharacterChart.form
  simpa using h₁.symm.trans h₂

end CharacterChart
end NonlinearHodge.PaperGeometry.SemisimpleEnergy
end