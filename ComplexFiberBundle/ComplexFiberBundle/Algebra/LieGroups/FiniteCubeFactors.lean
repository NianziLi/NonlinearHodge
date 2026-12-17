import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ChartedSpace

noncomputable section
open Set Filter Topology ChartedSpace
open scoped unitInterval
namespace ComplexFiberBundle.Algebra.LieGroups.CubeSections

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Q L : Type*} [TopologicalSpace Q] [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L]

/-- A map that is a composite of continuous maps through a finite real cube. -/
def Factors (u : Q → L) : Prop :=
  ∃ (n : ℕ) (a : Q → Fin n → ℝ) (b : (Fin n → ℝ) → L),
    Continuous a ∧ (∀ x, a x ∈ Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧
    ∀ x, b (a x) = u x

omit [Group L] [IsTopologicalGroup L] in
theorem Factors.const (v : L) : Factors (fun _ : Q => v) :=
  ⟨0, fun _ => 0, fun _ => v, continuous_const, fun _ => ⟨le_rfl,zero_le_one⟩,
    continuousOn_const, fun _ => rfl⟩

theorem Factors.inv {u : Q → L} (hu : Factors u) : Factors (fun x => (u x)⁻¹) := by
  obtain ⟨n,a,b,ha,hb,hc,h⟩ := hu
  exact ⟨n,a,fun z => (b z)⁻¹,ha,hb,hc.inv,fun x => congrArg Inv.inv (h x)⟩

theorem Factors.mul {u v : Q → L} (hu : Factors u) (hv : Factors v) :
    Factors (fun x => u x * v x) := by
  obtain ⟨m,a,b,ha,hb,hc,h⟩ := hu
  obtain ⟨n,c,d,ja,jb,jc,j⟩ := hv
  let p : (Fin (m+n) → ℝ) → (Fin m → ℝ) := fun z i => z (Fin.castAdd n i)
  let q : (Fin (m+n) → ℝ) → (Fin n → ℝ) := fun z i => z (Fin.natAdd m i)
  have hp : Continuous p := continuous_pi (fun _ => continuous_apply _)
  have hq : Continuous q := continuous_pi (fun _ => continuous_apply _)
  have mp : MapsTo p (Icc 0 1) (Icc 0 1) :=
    fun _ hh => ⟨fun _ => hh.1 _,fun _ => hh.2 _⟩
  have mq : MapsTo q (Icc 0 1) (Icc 0 1) :=
    fun _ hh => ⟨fun _ => hh.1 _,fun _ => hh.2 _⟩
  refine ⟨m+n,fun x => Fin.append (a x) (c x),fun z => b (p z) * d (q z),
    (Fin.continuous_append m n).comp (ha.prodMk ja),?_,
    (hc.comp hp.continuousOn mp).mul (jc.comp hq.continuousOn mq),?_⟩
  · intro x
    constructor
    · intro i
      induction i using Fin.addCases with
      | left k => simp only [Fin.append_left]; exact (hb x).1 k
      | right k => simp only [Fin.append_right]; exact (jb x).1 k
    · intro i
      induction i using Fin.addCases with
      | left k => simp only [Fin.append_left]; exact (hb x).2 k
      | right k => simp only [Fin.append_right]; exact (jb x).2 k
  · intro x
    have h₁ : p (Fin.append (a x) (c x)) = a x := funext (Fin.append_left _ _)
    have h₂ : q (Fin.append (a x) (c x)) = c x := funext (Fin.append_right _ _)
    simp only [h₁,h₂,h,j]

omit [IsTopologicalGroup L] in
/-- A chart at the identity contains the image of a small affine cube. -/
theorem smallMaps (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ChartedSpace V L] :
    ∃ U ∈ 𝓝 (1 : L), ∀ u : Q → L, Continuous u → (∀ x, u x ∈ U) → Factors u := by
  let n := Module.finrank ℝ V
  let e : V ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let a := (chartAt V (1 : L)).trans e.toHomeomorph.toOpenPartialHomeomorph
  have hs : (1 : L) ∈ a.source := ⟨mem_chart_source _ _,mem_univ _⟩
  let c := a 1
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (a.open_target.mem_nhds (a.map_source hs))
  let U := a.source ∩ a ⁻¹' Metric.ball c (r/2)
  have hU : U ∈ 𝓝 (1 : L) := inter_mem (a.open_source.mem_nhds hs)
    ((a.continuousAt hs).preimage_mem_nhds (Metric.ball_mem_nhds c (by positivity)))
  let D : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => c i + r * (z i - 1/2)
  have hd : Continuous D := by unfold D; fun_prop
  have md : MapsTo D (Icc 0 1) a.target := by
    intro z hz
    apply hb
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ r/2 by positivity)).mpr ?_)
      (by linarith)
    intro i
    have l : 0 ≤ z i := hz.1 i
    have h : z i ≤ 1 := hz.2 i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    change - (r/2) ≤ c i + r * (z i - 1/2) - c i ∧
      c i + r * (z i - 1/2) - c i ≤ r/2
    constructor <;> nlinarith
  refine ⟨U,hU,?_⟩
  intro u hu h
  let A : Q → (Fin n → ℝ) := fun x i => (a (u x) i - c i)/r + 1/2
  have ha : Continuous (fun x => a (u x)) :=
    a.continuousOn.comp_continuous hu (fun x => (h x).1)
  refine ⟨n,A,a.symm ∘ D,?_,?_,a.symm.continuousOn.comp hd.continuousOn md,?_⟩
  · exact continuous_pi fun i => ((((continuous_apply i).comp ha).sub continuous_const).div_const
      r).add continuous_const
  · intro x
    have e₁ (i : Fin n) : |a (u x) i - c i| < r/2 := by
      rw [← Real.norm_eq_abs]
      have e₂ : dist (a (u x)) c < r/2 := (h x).2
      rw [dist_eq_norm] at e₂
      exact (norm_le_pi_norm (a (u x) - c) i).trans_lt e₂
    constructor
    · intro i
      change 0 ≤ (a (u x) i - c i)/r + 1/2
      have := (le_div_iff₀ hr).mpr (show (-1/2) * r ≤ a (u x) i - c i by
        linarith [(abs_lt.mp (e₁ i)).1])
      linarith
    · intro i
      change (a (u x) i - c i)/r + 1/2 ≤ 1
      have := (div_le_iff₀ hr).mpr (show a (u x) i - c i ≤ 1/2 * r by
        linarith [(abs_lt.mp (e₁ i)).2])
      linarith
  · intro x
    have eq : D (A x) = a (u x) := by
      ext i
      unfold D A
      field_simp
      ring
    rw [Function.comp_apply,eq,a.left_inv (h x).1]

end ComplexFiberBundle.Algebra.LieGroups.CubeSections
end
