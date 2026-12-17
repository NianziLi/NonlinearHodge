import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleVariationChange
import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleMarkingSlice

/-! # Descent by the local equations of the two connections

The target of descent uses only the native tangent sequence. The two
splittings are characterized by stationarity and energy orthogonality.
The metric is characterized by the vertical Levi form of the energy.
-/

noncomputable section

open Filter
open scoped Manifold Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2600000

universe u v w
variable {S : ComplexManifold.{u}}

@[ext] structure NativeReconstruction (D : HiggsMorphisms.Object S) (x : D.total.carrier) where
  gm : NativeLift D x
  symplectic : NativeLift D x
  A : NativeVertical D x →ₗ[ℝ] NativeVertical D x
  B : NativeVertical D x →ₗ[ℝ] NativeVertical D x
  metric : NativeVertical D x → NativeVertical D x → ℝ

variable {D : HiggsMorphisms.Object S} {x : D.total.carrier}

namespace LocalVariation

variable (m : LocalVariation.{u,v} D x)

def data : NativeReconstruction D x :=
  ⟨m.flat, m.symplectic, m.complexA, m.complexB, m.metric⟩

theorem Change.data_eq {m n : LocalVariation.{u,v} D x} (c : Change m n) :
    m.data = n.data := by
  unfold data
  rw [c.flat_eq,c.symplectic_eq,c.complexA_eq,m.complexB_eq n,c.metric_eq]

/-- Coordinate tests use only derivatives of the given marking, the
fiber complex structures and the energy. -/
structure Solves (r : NativeReconstruction D x) : Prop where
  stationary : ∀ μ, m.db (r.gm.val μ) = 0
  orthogonal : ∀ μ, m.model.IsSymplecticCorrection μ
    (m.frame (Splittings.difference r.symplectic r.gm μ))
  betti : ∀ v, m.frame (r.A v) = m.model.A (m.frame v)
  dolbeault : ∀ v, r.B v = Complex.I • v
  potential : ∀ v w, r.metric v w =
    energyLeviTwoForm m.energy (Complex.I • ContinuousLinearMap.id ℝ S.model)
      m.model.AFamily (baseOrigin D x,m.betti x) (0,m.frame v) (0,m.model.A (m.frame w))

theorem solves : m.Solves m.data := by
  exact ⟨m.db_stationary,
    (reconstructedSymplecticLift_spec m.a m.hx m.model m.flat m.frame_higgs).1,
    m.frame_complexA,m.complexB_apply,
    fun v w => (m.energyLevi_vertical_metric m.center (m.frame v) (m.frame w)).symm⟩

theorem solves_iff (r : NativeReconstruction D x) : m.Solves r ↔ r = m.data := by
  refine ⟨fun h => ?_, fun he => he.symm ▸ m.solves⟩
  have hg := m.stationary_unique r.gm h.stationary
  refine NativeReconstruction.ext hg ?_ ?_ ?_ ?_
  · apply (reconstructedSymplecticLift_spec m.a m.hx m.model m.flat m.frame_higgs).2.2
    rw [← hg]
    exact h.orthogonal
  · exact LinearMap.ext fun v => m.frame.injective ((h.betti v).trans (m.frame_complexA v).symm)
  · exact LinearMap.ext fun v => (h.dolbeault v).trans (m.complexB_apply v).symm
  · exact funext fun v => funext fun w =>
      (h.potential v w).trans (m.energyLevi_vertical_metric m.center (m.frame v) (m.frame w))

theorem flat_eq_lift (M : LocalMarking D m.V) (hx : x ∈ M.chart.source)
    (hb : m.betti =ᶠ[𝓝 x] M.betti) : m.flat = M.lift hx :=
  (m.stationary_unique (M.lift hx) (M.stationary_of_germ hx hb)).symm

end LocalVariation

/-- An open cover with pointwise smooth-locus models. Coordinates can
change nonlinearly and can take values in different model spaces. -/
structure VariationAtlas (D : HiggsMorphisms.Object S) (ι : Type w) where
  domain : ι → TopologicalSpace.Opens D.total.carrier
  covers : ∀ x, ∃ i, x ∈ domain i
  chart : ∀ i x, x ∈ domain i → LocalVariation.{u,v} D x
  overlap : ∀ i j x hi hj, Nonempty (LocalVariation.Change (chart i x hi) (chart j x hj))

namespace VariationAtlas

variable {ι : Type w} (a : VariationAtlas.{u,v,w} D ι)

def descend (x : D.total.carrier) : NativeReconstruction D x :=
  (a.chart (a.covers x).choose x (a.covers x).choose_spec).data

theorem descend_eq (i : ι) (hx : x ∈ a.domain i) :
    a.descend x = (a.chart i x hx).data := by
  obtain ⟨c⟩ := a.overlap (a.covers x).choose i x (a.covers x).choose_spec hx
  exact c.data_eq

def Solves (r : ∀ x, NativeReconstruction D x) : Prop :=
  ∀ i x hx, (a.chart i x hx).Solves (r x)

theorem solves : a.Solves a.descend := by
  intro i x hx
  exact ((a.chart i x hx).solves_iff _).mpr (a.descend_eq i hx)

theorem unique {r : ∀ x, NativeReconstruction D x} (h : a.Solves r) : r = a.descend := by
  funext x
  obtain ⟨i, hx⟩ := a.covers x
  exact (((a.chart i x hx).solves_iff _).mp (h i x hx)).trans (a.descend_eq i hx).symm

theorem existsUnique : ∃! r, a.Solves r := ⟨a.descend,a.solves,fun _ => a.unique⟩

theorem gm_iff (i : ι) (hx : x ∈ a.domain i) (L : NativeLift D x) :
    L = (a.descend x).gm ↔ ∀ μ, (a.chart i x hx).db (L.val μ) = 0 := by
  rw [a.descend_eq i hx]
  exact ⟨fun h => h.symm ▸ (a.chart i x hx).db_stationary,(a.chart i x hx).stationary_unique L⟩

theorem symplectic_iff (i : ι) (hx : x ∈ a.domain i) (L : NativeLift D x) :
    let m := a.chart i x hx
    L = (a.descend x).symplectic ↔ ∀ μ, m.model.IsSymplecticCorrection μ
      (m.frame (Splittings.difference L (a.descend x).gm μ)) := by
  intro m
  rw [a.descend_eq i hx]
  have h := reconstructedSymplecticLift_spec m.a m.hx m.model m.flat m.frame_higgs
  exact ⟨fun he => he.symm ▸ h.1, h.2.2 L⟩

theorem gm_eq_slice (i : ι) (hx : x ∈ a.domain i)
    (M : LocalMarking D (a.chart i x hx).V) (hM : x ∈ M.chart.source)
    (hb : (a.chart i x hx).betti =ᶠ[𝓝 x] M.betti) :
    (a.descend x).gm = M.lift hM := by
  rw [a.descend_eq i hx]
  exact (a.chart i x hx).flat_eq_lift M hM hb

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
