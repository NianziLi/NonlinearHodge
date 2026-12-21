import NonlinearBKNMorphism.Geometry.Correspondence.TotalModel

/-!
# Integrating an almost complex structure on a real manifold

In the real atlas, vanishing of the coordinate Nijenhuis tensors
is equivalent to the existence of smooth complex coordinates.
The same model works over all connected components.
-/

noncomputable section
open Filter
open scoped Manifold ContDiff Topology
open ComplexFiberBundle.Geometry.HodgeVariation.SliceNN

namespace NonlinearBKNMorphism.Graphs.ComplexCoordinates

set_option maxHeartbeats 800000

variable {D X : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ,D) ∞ X]

variable {J : X → D →ₗ[ℝ] D}

/-- Vanishing in the real coordinate atlas, including the overlap
points which are not themselves centers of those coordinates. -/
def NijenhuisZero (J : X → D →ₗ[ℝ] D) : Prop :=
  ∀ p z, z ∈ (chartAt D p).target → ∀ v w, nijenhuis (inCoordinates J p) z v w = 0

def SmoothEndomorphism (J : X → D →ₗ[ℝ] D) : Prop :=
  ∀ p, ContDiffOn ℝ ∞ (inCoordinates J p) (chartAt D p).target

theorem complex_chart (hs : ∀ x v, J x (J x v) = -v) (hd : SmoothEndomorphism J)
    (hn : NijenhuisZero J) (p : X) :
    ∃ c : Chart J (Model D), p ∈ c.e.source ∧
      ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,Model D) ∞ c.e c.e.source := by
  let a := chartAt D p
  have hp : p ∈ a.source := mem_chart_source D p
  obtain ⟨A⟩ := real_model (J p) (hs p)
  obtain ⟨b,hb,_,hc⟩ := complexCoordinates A a.open_target (a.map_source hp)
    (hd p) (inCoordinates_square hs p) (hn p)
  let e := a.trans b
  have da (x : X) (hx : x ∈ a.source) : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ a x :=
    contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds hx)
  have db (y : D) (hy : y ∈ b.source) : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,Model D) ∞ b y :=
    contMDiffAt_iff_contDiffAt.mpr (hc y hy).1
  have fwd (x : X) (hx : x ∈ e.source) : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,Model D) ∞ e x :=
    (db _ hx.2).comp x (da _ hx.1)
  refine ⟨⟨e,fun x hx => (fwd x hx).of_le (by simp),?_,?_⟩,⟨hp,hb⟩,
    fun x hx => (fwd x hx).contMDiffWithinAt⟩
  · intro y hy
    have hi : ContMDiffAt 𝓘(ℝ,Model D) 𝓘(ℝ,D) ∞ b.symm y := by
      apply contMDiffAt_iff_contDiffAt.mpr
      have h := (hc (b.symm y) (b.map_target hy.1)).2.1
      rwa [b.right_inv hy.1] at h
    have hj : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ a.symm (b.symm y) :=
      contMDiffOn_chart_symm.contMDiffAt (a.open_target.mem_nhds hy.2)
    exact (hj.comp y hi).of_le (by simp)
  · intro x hx v
    change realD D (Model D) (b ∘ a) x _ = Complex.I • realD D (Model D) (b ∘ a) x _
    rw [realD_comp (f := a) (g := b) x ((db (a x) hx.2).mdifferentiableAt (by simp))
        ((da _ hx.1).mdifferentiableAt (by simp)),realD_model]
    have h := (hc (a x) hx.2).2.2 (realD D D a x v)
    exact (congrArg (fderiv ℝ b (a x)) (inCoordinates_apply J p hx.1 v)).symm.trans h

theorem smooth_cover (hs : ∀ x v, J x (J x v) = -v) (hd : SmoothEndomorphism J)
    (hn : NijenhuisZero J) : ∃ C : Cover J (Model D), C.Smooth := by
  choose c h hc using complex_chart hs hd hn
  exact ⟨⟨c,h⟩,hc⟩

theorem Cover.nijenhuis_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : Cover J E) (hC : C.Smooth) (hd : SmoothEndomorphism J) : NijenhuisZero J := by
  intro p z hz v w
  let a := chartAt D p
  let c := C.atPoint (a.symm z)
  let e := a.symm.trans c.e
  have hz' : z ∈ e.source := ⟨hz,C.mem _⟩
  refine nijenhuis_of_chart (((hd p).contDiffAt (a.open_target.mem_nhds hz)).differentiableAt
    (by simp)) e hz' ?_ v w
  intro y hy
  have hi : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ a.symm y :=
    contMDiffOn_chart_symm.contMDiffAt (a.open_target.mem_nhds hy.1)
  have ha : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ a (a.symm y) :=
    contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds (a.map_target hy.1))
  have hc : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ c.e (a.symm y) :=
    (hC _).contMDiffAt (c.e.open_source.mem_nhds hy.2)
  have hj : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ c.e.symm (c.e (a.symm y)) :=
    (c.smooth_symm (hC _)).contMDiffAt (c.e.open_target.mem_nhds (c.e.map_source hy.2))
  refine ⟨contMDiffAt_iff_contDiffAt.mp (hc.comp y hi),?_,?_⟩
  · apply contMDiffAt_iff_contDiffAt.mp
    have h : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ a (c.e.symm (c.e (a.symm y))) := by
      rw [show c.e.symm (c.e (a.symm y)) = a.symm y from c.e.left_inv hy.2]
      exact ha
    exact h.comp _ hj
  intro u
  have hinv := realD_left_inv (D := D) (A := D) a (a.map_target hy.1)
    (ha.mdifferentiableAt (by simp)) (by
      rw [a.right_inv hy.1]
      exact hi.mdifferentiableAt (by simp)) (J (a.symm y) (realD D D a.symm y u))
  rw [a.right_inv hy.1] at hinv
  have hchain := realD_comp (g := c.e) (f := a.symm) y
    (hc.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  rw [realD_model] at hchain
  change fderiv ℝ (c.e ∘ a.symm) y _ = Complex.I • fderiv ℝ (c.e ∘ a.symm) y _
  rw [hchain]
  exact (congrArg (realD D E c.e (a.symm y)) hinv).trans (c.cr _ hy.2 _)

theorem integrability_iff (hs : ∀ x v, J x (J x v) = -v) (hd : SmoothEndomorphism J) :
    NijenhuisZero J ↔ ∃ C : Cover J (Model D), C.Smooth :=
  ⟨smooth_cover hs hd,fun ⟨C,hC⟩ => C.nijenhuis_zero hC hd⟩

end NonlinearBKNMorphism.Graphs.ComplexCoordinates
