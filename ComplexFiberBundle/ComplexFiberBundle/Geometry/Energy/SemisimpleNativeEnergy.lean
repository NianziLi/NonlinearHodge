import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleVariationDescent

/-! # The energy two-form on the total-space tangent

The product differential consists of the original tangent projection
and the differential of a local Betti marking. Pulling the full Levi
form back along this pair retains both mixed and horizontal components.
-/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalVariation

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2400000

universe u v

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  (m : LocalVariation.{u,v} D x)

/-- The full energy two-form, pulled back to the underlying real tangent. -/
def nativeEnergyForm : D.total.model →L[ℝ] D.total.model →L[ℝ] ℝ :=
  let dπ : D.total.model →L[ℂ] S.model :=
    mfderiv 𝓘(ℂ,D.total.model) 𝓘(ℂ,S.model) D.projection x
  let d := (dπ.restrictScalars ℝ).prod m.db
  (energyLeviTwoForm m.energy (Complex.I • ContinuousLinearMap.id ℝ S.model)
    m.model.AFamily (baseOrigin D x,m.betti x)).bilinearComp d d

theorem nativeEnergyForm_apply (u v : D.total.model) :
    m.nativeEnergyForm u v =
      energyLeviTwoForm m.energy (Complex.I • ContinuousLinearMap.id ℝ S.model)
        m.model.AFamily (baseOrigin D x,m.betti x)
        ((TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x) u,m.db u)
        ((TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x) v,m.db v) :=
  rfl

/-- Changes of marking preserve the form on all pairs of tangent vectors. -/
theorem Change.nativeEnergyForm_eq {m n : LocalVariation.{u,v} D x} (c : Change m n) :
    m.nativeEnergyForm = n.nativeEnergyForm := by
  let p := (baseOrigin D x,m.betti x)
  let g := fun q : S.model × m.V => (q.1,c.ψ q.2)
  let I := Complex.I • ContinuousLinearMap.id ℝ S.model
  have hg : ContDiffAt ℝ 2 g p := contDiffAt_fst.prodMk (c.smooth.comp p contDiffAt_snd)
  have he : g p = (baseOrigin D x,n.betti x) := Prod.ext rfl c.overlap.self_of_nhds.symm
  have hE : ContDiffAt ℝ 2 n.energy (g p) := by
    rw [he, ← n.center]
    exact n.model.energy_smooth
  have hA : DifferentiableAt ℝ n.model.AFamily (g p).2 := by
    rw [he, ← n.center]
    exact n.model.AFamily_differentiable
  have deriv (q : S.model × m.V) (hq : DifferentiableAt ℝ c.ψ q.2) (a : S.model × m.V) :
      fderiv ℝ g q a = (a.1,fderiv ℝ c.ψ q.2 a.2) := by
    have fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ S.model m.V) q := hasFDerivAt_fst
    have snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ S.model m.V) q := hasFDerivAt_snd
    have dh : HasFDerivAt g _ q := fst.prodMk (hq.hasFDerivAt.comp q snd)
    rw [dh.fderiv]
    rfl
  have near : Tendsto Prod.snd (𝓝 p) (𝓝 (m.betti x)) := continuous_snd.continuousAt
  have inter : ∀ᶠ q in 𝓝 p, ∀ a, fderiv ℝ g q ((I.prodMap (m.model.AFamily q.2)) a) =
      (I.prodMap (n.model.AFamily (g q).2)) (fderiv ℝ g q a) := by
    filter_upwards [near.eventually c.hol, near.eventually (c.smooth.eventually (by simp))]
      with q hq hd
    intro a
    have d := deriv q (hd.differentiableAt (by norm_num))
    rw [d,d]
    exact Prod.ext rfl (hq a.2)
  let dπ := TangentSequence.projection (E := D.total.model) (B := S.model) D.projection x
  have transported (w : D.total.model) :
      fderiv ℝ g p (dπ w,m.db w) = (dπ w,n.db w) := by
    rw [deriv p (c.smooth.differentiableAt (by norm_num)), c.deriv]
    rfl
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have h := energyLeviTwoForm_changeCoordinates I m.model.AFamily I n.model.AFamily
    hg hE hA c.energy inter (dπ u,m.db u) (dπ v,m.db v)
  rw [transported, transported, he] at h
  exact h

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalVariation
