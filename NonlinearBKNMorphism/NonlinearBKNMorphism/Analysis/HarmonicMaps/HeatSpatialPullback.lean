import NonlinearBKNMorphism.Analysis.HarmonicMaps.HeatSpatialOrder

noncomputable section
open Set
open scoped ContDiff Topology
namespace ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I : Set ℝ} {U : Set E}
    {w g : ℝ × E → F} {n k : ℕ}

/-- Extra spatial differentiability can be checked locally in space. -/
theorem spatialOrder_local (hI : IsOpen I)
    (h : ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ SpatialOrder I V n k w) :
    SpatialOrder I U n k w := by
  induction k generalizing w with
  | zero =>
    constructor
    · intro p hp
      obtain ⟨V,hV,hp',h'⟩ := h p.2 hp.2
      exact (h'.1.contDiffAt ((hI.prod hV).mem_nhds ⟨hp.1,hp'⟩)).contDiffWithinAt
    intro t ht x hx
    obtain ⟨V,hV,hx',h'⟩ := h x hx
    exact ((h'.2 t ht).contDiffAt (hV.mem_nhds hx')).contDiffWithinAt
  | succ k ih =>
    constructor
    · apply ih
      intro x hx
      obtain ⟨V,hV,hx',h'⟩ := h x hx
      exact ⟨V,hV,hx',h'.1⟩
    intro v
    apply ih
    intro x hx
    obtain ⟨V,hV,hx',h'⟩ := h x hx
    exact ⟨V,hV,hx',h'.2 v⟩

theorem SpatialJets.add (hw : SpatialJets I U n w) (hg : SpatialJets I U n g)
    (ho : IsOpen U) : SpatialJets I U n (fun p => w p + g p) := by
  intro j
  exact ((hw j).prodMk (hg j) ho).comp ho isOpen_univ
    (N:=fun z : F × F => z.1 + z.2) (contDiff_fst.add contDiff_snd).contDiffOn
    (mapsTo_univ _ _)

theorem spatialJets_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ × E → F)
    (ho : IsOpen U) (h : ∀ i ∈ s, SpatialJets I U n (f i)) :
    SpatialJets I U n (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fun _ => spatialOrder_static (f:=fun _ => (0:F)) ho contDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))) ho

private theorem pullbackOrder [FiniteDimensional ℝ E]
    {A : Type (max u v)} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ × E → A} {φ : E → E} (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (h : SpatialJets I univ n f) :
    SpatialOrder I U n k (fun p => f (p.1,φ p.2)) := by
  induction k generalizing A with
  | zero =>
    have hq : ContDiffOn ℝ n (fun p : ℝ × E => (p.1,φ p.2)) (I ×ˢ U) :=
      contDiffOn_fst.prodMk ((contDiffOn_infty.mp hφ n).comp contDiffOn_snd
        (fun p hp => hp.2))
    exact ⟨(h 0).1.comp hq (fun p hp => ⟨hp.1,mem_univ _⟩),
      fun t ht => ((h 0).2 t ht).comp hφ (mapsTo_univ _ _)⟩
  | succ k ih =>
    refine ⟨ih h,?_⟩
    intro v
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by simp)
    have hv : SpatialOrder I U n k (fun p => fderiv ℝ φ p.2 v) :=
      spatialOrder_static (f:=fun z => fderiv ℝ φ z v) hU (hd.clm_apply contDiffOn_const)
    have h₁ := (ih (h.derivative isOpen_univ)).prodMk hv hU
    have h₂ := h₁.comp hU isOpen_univ (N:=fun z : (E →L[ℝ] A) × E => z.1 z.2)
      (contDiff_fst.clm_apply contDiff_snd).contDiffOn (mapsTo_univ _ _)
    refine h₂.congr hU ?_
    intro p hp
    have h₃ := (h 0).slice isOpen_univ p.1 hp.1 (φ p.2) (mem_univ _)
    have h₄ := (hφ.contDiffAt (hU.mem_nhds hp.2)).differentiableAt (by simp)
    exact congrArg (fun L : E →L[ℝ] A => L v)
      (h₃.hasFDerivAt.comp p.2 h₄.hasFDerivAt).fderiv

/-- A time-independent smooth spatial coordinate change preserves joint
regularity of every spatial derivative. -/
theorem SpatialJets.pullback [FiniteDimensional ℝ E]
    (h : SpatialJets I univ n w) {φ : E → E} (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) :
    SpatialJets I U n (fun p => w (p.1,φ p.2)) := by
  have h' : SpatialJets I univ n (fun p => (w p,(0:E))) :=
    fun k => (h k).prodMk
      (spatialOrder_static (f:=fun _ => (0:E)) isOpen_univ contDiffOn_const) isOpen_univ
  intro k
  have hh := pullbackOrder.{u,v} (k:=k) hU hφ h'
  exact hh.comp hU isOpen_univ (N:=Prod.fst) contDiffOn_fst (mapsTo_univ _ _)

end ComplexFiberBundle.Analysis.HarmonicMaps.HeatFlow.Parametrix
end
