import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleLocalVariation
import ComplexFiberBundle.Geometry.Energy.EnergyLeviCoordinateChange

/-! # The local metric from the energy potential

A change of flat coordinates preserving the energy germ and intertwining
the varying complex structures preserves the fiber metric.
-/

noncomputable section

open Filter
open scoped Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalVariation

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1800000

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  (m n : LocalVariation D x)

/-- Recover the real inner product by inserting the complex structure
in the second vertical slot of the energy form. -/
theorem energyLevi_vertical_metric
    (atCenter : m.transition (baseOrigin D x) (m.q (baseOrigin D x) m.y) = m.betti x)
    (v w : m.V) :
    energyLeviTwoForm m.energy (Complex.I • ContinuousLinearMap.id ℝ S.model)
      m.model.AFamily (baseOrigin D x,m.betti x) (0,v) (0,m.model.A w) =
      @inner ℝ m.V _ v w := by
  rw [← atCenter]
  have h : m.model.energyForm (0,v) (0,m.model.A w) =
      productLeviForm m.energy baseJ m.model.AFamily
        (baseOrigin D x,m.transition (baseOrigin D x) (m.q (baseOrigin D x) m.y))
        (0,v) (0,m.model.A w) :=
    energyLeviTwoForm_apply m.energy (Complex.I • ContinuousLinearMap.id ℝ S.model)
      m.model.AFamily _ _ _ _ m.model.energy_smooth m.model.AFamily_differentiable
  rw [m.model.fiber_potential,m.model.A_orthogonal] at h
  exact h

/-- In flat product coordinates the vertical derivative of an energy
preserving holomorphic change of marking is an isometry. -/
theorem isometry_of_energy {ψ : m.V → n.V}
    (atCenter : m.transition (baseOrigin D x) (m.q (baseOrigin D x) m.y) = m.betti x)
    (atCenter' : n.transition (baseOrigin D x) (n.q (baseOrigin D x) n.y) = n.betti x)
    (center : n.betti x = ψ (m.betti x))
    (smooth : ContDiffAt ℝ 2 ψ (m.betti x))
    (energy : m.energy =ᶠ[𝓝 (baseOrigin D x,m.betti x)] n.energy ∘ (fun p => (p.1,ψ p.2)))
    (hol : ∀ᶠ z in 𝓝 (m.betti x), ∀ v, fderiv ℝ ψ z (m.model.AFamily z v) =
      n.model.AFamily (ψ z) (fderiv ℝ ψ z v)) (v w : m.V) :
    @inner ℝ n.V _ (fderiv ℝ ψ (m.betti x) v) (fderiv ℝ ψ (m.betti x) w) =
      @inner ℝ m.V _ v w := by
  let p := (baseOrigin D x,m.betti x)
  let g := fun q : S.model × m.V => (q.1,ψ q.2)
  let I := Complex.I • ContinuousLinearMap.id ℝ S.model
  have hg : ContDiffAt ℝ 2 g p := contDiffAt_fst.prodMk (smooth.comp p contDiffAt_snd)
  have he : g p = (baseOrigin D x,n.betti x) := Prod.ext rfl center.symm
  have hE : ContDiffAt ℝ 2 n.energy (g p) := by
    rw [he, ← atCenter']
    exact n.model.energy_smooth
  have hA : DifferentiableAt ℝ n.model.AFamily (g p).2 := by
    rw [he, ← atCenter']
    exact n.model.AFamily_differentiable
  have deriv (q : S.model × m.V) (hq : DifferentiableAt ℝ ψ q.2) (a : S.model × m.V) :
      fderiv ℝ g q a = (a.1,fderiv ℝ ψ q.2 a.2) := by
    have fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ S.model m.V) q := hasFDerivAt_fst
    have snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ S.model m.V) q := hasFDerivAt_snd
    have dh : HasFDerivAt g _ q := fst.prodMk (hq.hasFDerivAt.comp q snd)
    rw [dh.fderiv]
    rfl
  have near : Tendsto Prod.snd (𝓝 p) (𝓝 (m.betti x)) := continuous_snd.continuousAt
  have inter : ∀ᶠ q in 𝓝 p, ∀ a, fderiv ℝ g q ((I.prodMap (m.model.AFamily q.2)) a) =
      (I.prodMap (n.model.AFamily (g q).2)) (fderiv ℝ g q a) := by
    filter_upwards [near.eventually hol,near.eventually (smooth.eventually (by simp))]
      with q hq hd
    intro a
    have d := deriv q (hd.differentiableAt (by norm_num))
    rw [d,d]
    exact Prod.ext rfl (hq a.2)
  have h := energyLeviTwoForm_changeCoordinates I m.model.AFamily I n.model.AFamily
    hg hE hA energy inter (0,v) (0,m.model.A w)
  have atA : fderiv ℝ ψ (m.betti x) (m.model.A w) =
      n.model.A (fderiv ℝ ψ (m.betti x) w) := by
    have hw := hol.self_of_nhds w
    rw [← center, ← atCenter, ← atCenter', m.model.AFamily_at, n.model.AFamily_at] at hw
    rwa [atCenter] at hw
  have dp := deriv p (smooth.differentiableAt (by norm_num))
  rw [dp,dp,he] at h
  change energyLeviTwoForm m.energy I m.model.AFamily (baseOrigin D x,m.betti x) (0,v)
      (0,m.model.A w) =
    energyLeviTwoForm n.energy I n.model.AFamily (baseOrigin D x,n.betti x)
      (0,fderiv ℝ ψ (m.betti x) v) (0,fderiv ℝ ψ (m.betti x) (m.model.A w)) at h
  rw [atA,m.energyLevi_vertical_metric atCenter,n.energyLevi_vertical_metric atCenter'] at h
  exact h.symm

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalVariation
