import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleLocalVariation
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleLocalDerivative
import ComplexFiberBundle.Geometry.Energy.SemisimpleEnergyIsometry

/-! # Changes of local Betti marking

We require agreement of the energy functions and holomorphicity of
the change of Betti coordinates. The metric, both lifts and the vertical
operators are then independent of the choice of local marking.
-/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalVariation

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2600000

universe u v

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  (m n : LocalVariation.{u,v} D x)

theorem center : m.transition (baseOrigin D x) (m.q (baseOrigin D x) m.y) = m.betti x := by
  have h := m.germ.self_of_nhds
  change m.transition (baseOrigin D x) (m.q (baseOrigin D x) m.y) =
    m.betti (m.a.chart.symm (m.q (baseOrigin D x) m.y,
      (chartAt S.model (D.projection x)).symm (baseOrigin D x))) at h
  rw [m.anchor] at h ⊢
  unfold baseOrigin at h ⊢
  have pair : ((m.a.chart x).1,D.projection x) = m.a.chart x :=
    Prod.ext rfl (m.a.adapted x m.hx).symm
  rw [(chartAt S.model (D.projection x)).left_inv (mem_chart_source S.model (D.projection x)),
    pair,m.a.chart.left_inv m.hx] at h
  exact h

def db : D.total.model →L[ℝ] m.V :=
  mfderiv 𝓘(ℝ,D.total.model) 𝓘(ℝ,m.V) m.betti x

theorem db_vertical (v : NativeVertical D x) : m.db v.val = m.frame v :=
  localBetti_vertical m.a m.hx m.model m.regular m.anchor m.germ v

theorem db_stationary (μ : S.model) : m.db (m.flat.val μ) = 0 :=
  localBetti_stationary m.a m.hx m.model m.regular m.anchor m.germ μ

theorem stationary_unique (L : NativeLift D x) (h : ∀ μ, m.db (L.val μ) = 0) :
    L = m.flat := by
  apply Subtype.ext
  apply LinearMap.ext
  intro μ
  let v : NativeVertical D x := Splittings.difference m.flat L μ
  have hz : m.frame v = 0 := by
    rw [← m.db_vertical]
    change m.db (L.val μ - m.flat.val μ) = 0
    erw [map_sub, h, m.db_stationary, sub_zero]
  have hv := m.frame.injective (hz.trans (map_zero m.frame).symm)
  exact sub_eq_zero.mp (congrArg Subtype.val hv)

theorem frame_complexA (v : NativeVertical D x) :
    m.frame (m.complexA v) = m.model.A (m.frame v) :=
  transportEnd_map m.frame m.model.A.toLinearMap v

/-- The change acts only in Betti coordinates. No linearity of the
coordinate change or metric compatibility is imposed. -/
structure Change where
  ψ : m.V → n.V
  overlap : n.betti =ᶠ[𝓝 x] ψ ∘ m.betti
  smooth : ContDiffAt ℝ 2 ψ (m.betti x)
  energy : m.energy =ᶠ[𝓝 (baseOrigin D x,m.betti x)]
    n.energy ∘ (fun p => (p.1,ψ p.2))
  hol : ∀ᶠ z in 𝓝 (m.betti x), ∀ v, fderiv ℝ ψ z (m.model.AFamily z v) =
    n.model.AFamily (ψ z) (fderiv ℝ ψ z v)

namespace Change

variable {m n} (c : Change m n)

theorem deriv (w : D.total.model) :
    n.db w = fderiv ℝ c.ψ (m.betti x) (m.db w) := by
  have hd : DifferentiableAt ℝ c.ψ (m.betti x) := c.smooth.differentiableAt (by norm_num)
  unfold db
  rw [c.overlap.mfderiv_eq, mfderiv_comp x hd.mdifferentiableAt m.regular,
    mfderiv_eq_fderiv]
  rfl

include c in
theorem flat_eq : m.flat = n.flat := by
  apply n.stationary_unique
  intro μ
  erw [c.deriv,m.db_stationary,map_zero]

theorem frame_eq (v : NativeVertical D x) :
    n.frame v = fderiv ℝ c.ψ (m.betti x) (m.frame v) := by
  erw [← m.db_vertical,← n.db_vertical,c.deriv]

include c in
theorem complexA_eq : m.complexA = n.complexA := by
  apply LinearMap.ext
  intro v
  apply n.frame.injective
  rw [n.frame_complexA,c.frame_eq,c.frame_eq,m.frame_complexA]
  have hv := c.hol.self_of_nhds (m.frame v)
  have he : n.betti x = c.ψ (m.betti x) := c.overlap.self_of_nhds
  rw [← he, ← m.center, ← n.center, m.model.AFamily_at, n.model.AFamily_at] at hv
  rwa [m.center] at hv

include c in
theorem metric_eq : m.metric = n.metric := by
  funext v w
  unfold metric
  rw [c.frame_eq,c.frame_eq]
  exact (m.isometry_of_energy n m.center n.center c.overlap.self_of_nhds
    c.smooth c.energy c.hol (m.frame v) (m.frame w)).symm

end Change

theorem complexB_eq : m.complexB = n.complexB := by
  apply LinearMap.ext
  intro v
  rw [m.complexB_apply,n.complexB_apply]

theorem Change.symplectic_eq {m n : LocalVariation.{u,v} D x} (c : Change m n) :
    m.symplectic = n.symplectic := by
  rw [m.symplectic_formula,n.symplectic_formula,c.flat_eq,c.complexA_eq,m.complexB_eq n]

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.LocalVariation
