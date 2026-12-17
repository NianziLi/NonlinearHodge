import ComplexFiberBundle.Geometry.HodgeVariation.TransversePlaques
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedCurveBase

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000


namespace Isomonodromy
variable {B D Y W : Type*} [TopologicalSpace B] {plots : Plots D}
    (T : ComplexBase B) (π : D → B) (k : D → Y) (C : GeometricChart plots) (x : C.D.Pts)

/-- A local defining submersion for a smooth foliation transverse to
the projection. The label k, with arbitrary target set, is constant
on each plaque. No regularity of k is required. -/
structure Plaque where
  m : ℕ
  p : Coord C.D.dim → Coord (T.dim (π (C.c x)))
  q : Coord C.D.dim → (Fin m → ℝ)
  read : ∀ᶠ w in 𝓝 x.val, ∃ a : C.D.Pts, a.val = w ∧
    π (C.c a) ∈ (T.c (π (C.c x))).source ∧ p w = T.c (π (C.c x)) (π (C.c a))
  base_smooth : ContDiffAt ℝ ∞ p x.val
  smooth : ContDiffAt ℝ ∞ q x.val
  transverse : Transverse (fderiv ℝ p x.val) (fderiv ℝ q x.val)
  leaves : ∀ᶠ w in 𝓝 (x.val,x.val), ∀ a b : C.D.Pts, a.val = w.1 → b.val = w.2 →
    q w.1 = q w.2 → k (C.c a) = k (C.c b)

/-- Only the coordinates in the single fiber through x are tested. -/
def fiberSlice : Set (Coord C.D.dim) :=
  {w | ∃ a : C.D.Pts, a.val = w ∧ π (C.c a) = π (C.c x)}

def FiberTrace (H : D → W) (P : Parameter) (c : P.Pts → W) (y : P.Pts) : Prop :=
  ∃ f : Coord C.D.dim → Coord P.dim, f x.val = y.val ∧
    ContDiffWithinAt ℝ ∞ f (fiberSlice π C x) x.val ∧
    ∀ᶠ a in 𝓝 x, π (C.c a) = π (C.c x) →
      ∃ b : P.Pts, b.val = f a.val ∧ c b = H (C.c a)

variable {T π k C x}

/-- The local projection onto the fiber is obtained by sliding
points along a plaque. Both points lie in the given quotient chart. -/
theorem Plaque.retract (h : Plaque T π k C x) :
    ∃ r : Coord C.D.dim → Coord C.D.dim, r x.val = x.val ∧ ContDiffAt ℝ ∞ r x.val ∧
      ∀ᶠ w in 𝓝 x.val, ∃ a b : C.D.Pts, a.val = w ∧ b.val = r w ∧
        π (C.c b) = π (C.c x) ∧ k (C.c b) = k (C.c a) := by
  obtain ⟨r,er,dr,hr⟩ := projection h.base_smooth h.smooth h.transverse
  have tr : Tendsto r (𝓝 x.val) (𝓝 x.val) := by
    simpa only [er] using dr.continuousAt.tendsto
  obtain ⟨z,hz,_,ez⟩ := h.read.self_of_nhds
  have hz' : z = x := Subtype.ext hz
  rw [hz'] at ez
  refine ⟨r,er,dr,?_⟩
  filter_upwards [h.read,tr.eventually h.read,hr,
    (tr.prodMk_nhds tendsto_id).eventually h.leaves] with w hw hu hd hl
  obtain ⟨a,ha,_,_⟩ := hw
  obtain ⟨b,hb,hb',eb⟩ := hu
  refine ⟨a,b,ha,hb,?_,hl b a hb ha hd.2⟩
  exact (T.c _).injOn hb' (T.mem _) (eb.symm.trans (hd.1.trans ez))

theorem Plaque.extend (h : Plaque T π k C x)
    {H : D → W} (hl : ∀ a b, k a = k b → H a = H b)
    {P : Parameter} {c : P.Pts → W} {y : P.Pts}
    (hf : FiberTrace π C x H P c y) :
    ∃ g : Coord C.D.dim → Coord P.dim, g x.val = y.val ∧
      ContDiffAt ℝ ∞ g x.val ∧
      ∀ᶠ w in 𝓝 x.val, ∃ (a : C.D.Pts) (b : P.Pts),
        a.val = w ∧ b.val = g w ∧ c b = H (C.c a) := by
  obtain ⟨r,er,dr,hr⟩ := h.retract
  obtain ⟨f,ef,df,he⟩ := hf
  have tr : Tendsto r (𝓝 x.val) (𝓝 x.val) := by
    simpa only [er] using dr.continuousAt.tendsto
  refine ⟨f ∘ r,by rw [Function.comp_apply,er,ef],?_,?_⟩
  · let s := r ⁻¹' fiberSlice π C x
    have hs : s ∈ 𝓝 x.val := by
      apply eventually_iff.mp
      filter_upwards [hr] with w h
      obtain ⟨a,b,_,hb,hb',_⟩ := h
      exact ⟨b,hb,hb'⟩
    exact (df.comp_of_eq x.val dr.contDiffWithinAt (show MapsTo r s _ from fun _ h => h)
      er).contDiffAt hs
  have hh := C.openD.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds he
  filter_upwards [hr,tr.eventually (eventually_iff.mpr hh)] with w hw hw'
  obtain ⟨a,b,ha,hb,hb',hk⟩ := hw
  obtain ⟨u,hu,eu⟩ := hw'
  have hub : u = b := Subtype.ext (eu.trans hb.symm)
  subst u
  obtain ⟨v,hv,ev⟩ := hu hb'
  exact ⟨a,v,ha,hv.trans (congrArg f hb),ev.trans (hl _ _ hk)⟩

end Isomonodromy

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
end
