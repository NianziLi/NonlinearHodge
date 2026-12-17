import ComplexFiberBundle.Geometry.HodgeVariation.IsomonodromyGerm
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e}
    {D : Type*} {plots : Plots D} {U : Set S} {s : S}


variable {H : D ≃ Part L A U}
    {T : HolProduct L A s} {C : GeometricChart plots} {a : C.D.Pts}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts} {r : S}

/-- Tangent coordinates of a marked comparison in the actual quotient
charts. These will be obtained from the smooth comparison theorem. -/
structure ProductGerm (H : D ≃ Part L A U) (T : HolProduct L A s)
    (C : GeometricChart plots) (a : C.D.Pts) (B : QuotientChart L (curveCoordinates A))
    (b : B.D.Pts) (r : S) where
  mem : (H (C.c a)).val.val.1 ∈ T.U
  center : (T.τ ⟨(H (C.c a)).val,mem⟩).2.val = chartPoint B b
  velocities : ∀ v, v ∈ HolProduct.velocities B s b ↔ FiberVelocity B s b v
  Z : Coord C.D.dim → Coord (A.baseDimension r) × Coord B.D.dim
  E : Coord C.D.dim ≃ₗ[ℝ] (Coord (A.baseDimension r) × ↥(HolProduct.velocities B s b))
  zero : Z a.val = (0,b.val)
  diff : DifferentiableAt ℝ Z a.val
  velocity : ∀ v, fderiv ℝ Z a.val v = ((E v).1,(E v).2.val)
  reads : ∀ᶠ z in 𝓝 a.val, ∃ (u : C.D.Pts) (w : B.D.Pts)
    (hu : (H (C.c u)).val.val.1 ∈ T.U),
    let F := T.τ ⟨(H (C.c u)).val,hu⟩
    u.val = z ∧ F.2.val = chartPoint B w ∧ Z z = ((Common.base A).c r F.1.val,w.val)

namespace ProductGerm

variable (k : ProductGerm H T C a B b r)

/-- The exact section with constant character. -/
def Retracts (R : Coord C.D.dim → Coord C.D.dim) : Prop :=
  R a.val = a.val ∧ ContDiffAt ℝ ∞ R a.val ∧
  ∀ᶠ z in 𝓝 a.val, ∃ (u v : C.D.Pts)
    (hu : (H (C.c u)).val.val.1 ∈ T.U)
    (hv : (H (C.c v)).val.val.1 ∈ T.U),
    u.val = z ∧ v.val = R z ∧
    T.τ ⟨(H (C.c v)).val,hv⟩ =
      ((T.τ ⟨(H (C.c u)).val,hu⟩).1,(T.τ ⟨(H (C.c a)).val,k.mem⟩).2)

theorem retracts (hs : SmoothInCharts H plots) : ∃ R, k.Retracts R :=
  horizontalSection_germ H hs T C a k.mem

theorem retract_coordinates {R : Coord C.D.dim → Coord C.D.dim} (h : k.Retracts R) :
    k.Z ∘ R =ᶠ[𝓝 a.val] fun z => ((k.Z z).1,b.val) := by
  have ht : Tendsto R (𝓝 a.val) (𝓝 a.val) := by
    simpa only [h.1] using h.2.1.continuousAt.tendsto
  filter_upwards [h.2.2,k.reads,ht.eventually k.reads] with z hz hu hv
  obtain ⟨u,v,h₁,h₂,eu,ev,hs⟩ := hz
  obtain ⟨u',w,hu',eu',_,hw⟩ := hu
  obtain ⟨v',t,hv',ev',ht',ht⟩ := hv
  have huu : u' = u := Subtype.ext (eu'.trans eu.symm)
  have hvv : v' = v := Subtype.ext (ev'.trans ev.symm)
  subst u' v'
  rw [hs] at ht' ht
  have htb : t = b := (chartPoint_open B).injective (ht'.symm.trans k.center)
  rw [Function.comp_apply,ht,hw,htb]
  rfl

/-- The derivative of the section is exactly the Gauss-Manin
projection in these coordinates. -/
theorem retract_derivative {R : Coord C.D.dim → Coord C.D.dim} (h : k.Retracts R)
    (v : Coord C.D.dim) :
    k.E (fderiv ℝ R a.val v) = ((k.E v).1,0) := by
  have dz : DifferentiableAt ℝ k.Z (R a.val) := by rw [h.1]; exact k.diff
  have dr := h.2.1.differentiableAt (by simp)
  have de := (k.retract_coordinates h).fderiv_eq (𝕜 := ℝ)
  have prod := k.diff.hasFDerivAt.fst.prodMk
    (hasFDerivAt_const b.val a.val (𝕜 := ℝ))
  rw [fderiv_comp _ dz dr,h.1,prod.fderiv] at de
  have eq := DFunLike.congr_fun de v
  change fderiv ℝ k.Z a.val (fderiv ℝ R a.val v) =
    ((fderiv ℝ k.Z a.val v).1,0) at eq
  rw [k.velocity,k.velocity] at eq
  have h₁ := congrArg Prod.fst eq
  have h₂ := congrArg Prod.snd eq
  exact Prod.ext h₁ (Subtype.ext h₂)

/-- A horizontal tangent is characterized by its base velocity and
stationary flat class. It is realized by the derivative of the genuine
isomonodromy leaf. -/
theorem horizontal {R : Coord C.D.dim → Coord C.D.dim} (h : k.Retracts R)
    (μ : Coord (A.baseDimension r)) :
    ∃! v, (k.E v).1 = μ ∧ (k.E v).2 = 0 ∧ fderiv ℝ R a.val v = v := by
  refine ⟨k.E.symm (μ,0),?_,?_⟩
  · dsimp only
    rw [k.E.apply_symm_apply]
    refine ⟨rfl,rfl,k.E.injective ?_⟩
    rw [k.retract_derivative h,k.E.apply_symm_apply]
  · rintro v ⟨e₁,e₂,_⟩
    apply k.E.injective
    rw [k.E.apply_symm_apply]
    exact Prod.ext e₁ e₂

end ProductGerm
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
end
