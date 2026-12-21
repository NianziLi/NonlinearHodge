import NonlinearBKNMorphism.Analysis.Bochner.SubordinateAtlas
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection
import NonlinearBKNMorphism.Geometry.Correspondence.GraphVolume

/-!
# Restricting balance to a cover

Refine the charts of a compact balanced manifold by any open cover.
The metric, its volume, and the unitary frame are unchanged. Each
patch carries the original density and the same differential equation.
-/

noncomputable section
namespace NonlinearBKNMorphism.Bochner
open Graphs Graphs.Hamiltonian MeasureTheory Set
open scoped Manifold ContDiff

variable {D T : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedSpace ℂ D]
    [FiniteDimensional ℝ D]
    [TopologicalSpace T] [T2Space T] [CompactSpace T] [ChartedSpace D T]
    [IsManifold 𝓘(ℝ,D) ∞ T]
    [MeasurableSpace T] [MeasurableSpace D]
    {μ : Measure T} {ν : Measure D} {A : VolumeAtlas μ ν}
    {n : ℕ} {g : Balanced A n} {f : T → Module.Basis (Fin n) ℂ D}

theorem refine_balance (hA : A.Regular) (fc : FrameCharts g f) {ι : Type*}
    (U : ι → Set T) (ho : ∀ j, IsOpen (U j)) (covers : ∀ x, ∃ j, x ∈ U j) :
    ∃ (A' : VolumeAtlas μ ν) (g' : Balanced A' n) (l : Fin A'.count → ι),
      A'.Regular ∧ FrameCharts g' f ∧ ∀ i, (A'.patch i).chart.source ⊆ U (l i) := by
  let p := fun a : Fin A.count × ι => (A.patch a.1).restrictOpen (U a.2) (ho a.2)
  have cf (a : Fin A.count × ι) :
      ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (p a).chart (p a).chart.source :=
    (hA.forward a.1).mono (fun _ h => h.1)
  have ci (a : Fin A.count × ι) :
      ContMDiffOn 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ (p a).chart.symm (p a).chart.target :=
    (hA.inverse a.1).mono (fun _ h => h.1)
  let C : VolumeCover μ ν (Fin A.count × ι) := {
    patch := p
    forward := fun a _ hx => (cf a).contMDiffAt ((p a).chart.open_source.mem_nhds hx)
    inverse := fun a _ hx => (ci a).contMDiffAt ((p a).chart.open_target.mem_nhds hx)
    covers := by
      intro x
      obtain ⟨i,hi⟩ := A.covers x
      obtain ⟨j,hj⟩ := covers x
      exact ⟨(i,j),hi,hj⟩ }
  let R := C.inBasis A.basis
  let a := fun i : Fin R.count => (C.index i).1
  let l := fun i : Fin R.count => (C.index i).2
  have eq (i : Fin R.count) (x : T) (hx : x ∈ (R.patch i).chart.source) :
      (R.patch i).jac x = (A.patch (a i)).jac x := indicator_of_mem hx.2 _
  have hj (i : Fin R.count) : ContinuousOn (R.patch i).jac (R.patch i).chart.source :=
    ((hA.jac (a i)).mono (show (R.patch i).chart.source ⊆ (A.patch (a i)).chart.source from
      fun _ h => h.1)).congr (eq i)
  let g' : Balanced R n := {
    D := fun i => g.D (a i)
    v := fun i => g.v (a i)
    w := fun i => g.w (a i)
    smooth := fun i j k y hy => g.smooth (a i) j k y hy.1
    closed := fun i k y hy => g.closed (a i) k y hy.1
    inverse := by
      intro i x hx M
      rw [eq i x hx]
      exact g.inverse (a i) x hx.1 M }
  exact ⟨R,g',l,⟨fun i => cf (C.index i),fun i => ci (C.index i),hj⟩,
    ⟨fun i => ci (C.index i),hj,fun i x hx => fc.first (a i) x hx.1,
      fun i x hx => fc.second (a i) x hx.1⟩,fun _ _ h => h.2⟩

end NonlinearBKNMorphism.Bochner
