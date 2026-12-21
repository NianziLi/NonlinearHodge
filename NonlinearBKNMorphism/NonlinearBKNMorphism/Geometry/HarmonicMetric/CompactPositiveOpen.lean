import NonlinearBKNMorphism.Geometry.HarmonicMetric.CompactPositiveScale
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ChernPullback

/-!
# Openness of strict positivity on a kernel

Use a tube about the model unit sphere to test positivity on a moving
kernel. Its dimension may jump. On a compact total space strict positivity
on one fiber then persists over a neighborhood in the base.
-/

noncomputable section
namespace NonlinearBKNMorphism.HarmonicMetric.CompactPositive

open Filter Set Subfibrations Bochner Coupling.Global
open scoped Manifold Topology ContDiff

set_option maxHeartbeats 1000000

variable {A B X S : Type}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [TopologicalSpace X] [ChartedSpace A X] [IsManifold 𝓘(ℂ,A) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

local notation "IX" => 𝓘(ℝ,A)
local notation "IS" => 𝓘(ℝ,B)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℂ,A)
local notation "IB" => 𝓘(ℂ,B)

local instance : FiniteDimensional ℝ A := Module.Finite.trans (R := ℝ) ℂ A
local instance : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B
local instance : IsManifold IC ∞ X := complexAtlasSmooth A X
local instance : IsManifold IX ∞ X := realAtlasOfComplex A X
local instance : IsManifold IB ∞ S := complexAtlasSmooth B S
local instance : IsManifold IS ∞ S := realAtlasOfComplex B S

variable (f : X → S) (hf : MDifferentiable 𝓘(ℂ,A) 𝓘(ℂ,B) f)

private def test (z : (A →L[ℝ] B) × Coupling.TwoForm A) : Prop :=
  ∀ v : A, z.1 v = 0 → v ≠ 0 → 0 < z.2 ![v,Complex.I • v]

omit [FiniteDimensional ℂ B] in
private theorem test_open :
    IsOpen {z : (A →L[ℝ] B) × Coupling.TwoForm A | test z} := by
  let r := fun v : A => ![v,Complex.I • v]
  have hr : Continuous r := by
    apply continuous_pi
    intro t
    fin_cases t
    · exact continuous_id
    · exact continuous_const.smul continuous_id
  let T := (A →L[ℝ] B) × Coupling.TwoForm A
  let β := fun p : T × A => p.1.2 (r p.2)
  let δ := fun p : T × A => p.1.1 p.2
  have hb : Continuous β := continuous_fst.snd.eval (hr.comp continuous_snd)
  have hd : Continuous δ := continuous_fst.fst.clm_apply continuous_snd
  have hop : IsOpen ((δ ⁻¹' {0})ᶜ ∪ β ⁻¹' Ioi 0) :=
    (isClosed_singleton.preimage hd).isOpen_compl.union (isOpen_Ioi.preimage hb)
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hs : ({z} : Set T) ×ˢ Metric.sphere (0:A) 1 ⊆ (δ ⁻¹' {0})ᶜ ∪ β ⁻¹' Ioi 0 := by
    rintro ⟨a,v⟩ ⟨ha,hv⟩
    change a = z at ha
    subst a
    by_cases h : z.1 v = 0
    · exact Or.inr (hz v h (by intro e; change v ∈ Metric.sphere (0:A) 1 at hv; simp [e] at hv))
    · exact Or.inl h
  obtain ⟨U,V,ho,_,hu,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0:A) 1) hop hs
  refine mem_of_superset (ho.mem_nhds (hu (mem_singleton z))) ?_
  intro a ha v hdv hne
  let t := ‖v‖⁻¹
  have ht : 0 < t := inv_pos.mpr (norm_pos_iff.mpr hne)
  have ht' : t • v ∈ Metric.sphere (0:A) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  have hzero : a.1 (t • v) = 0 := by rw [map_smul,hdv,smul_zero]
  have hp : 0 < a.2 (r (t • v)) :=
    (h (a := (a,t • v)) ⟨ha,hv ht'⟩).resolve_left fun hn => hn hzero
  have he : r (t • v) = ![t • v,t • (Complex.I • v)] := by
    funext q
    fin_cases q <;> simp [r,smul_comm t Complex.I]
  rw [he] at hp
  change 0 < Graphs.Hamiltonian.bilinear a.2 (t • v) (t • (Complex.I • v)) at hp
  rw [map_smul,map_smul (Graphs.Hamiltonian.bilinear a.2) t,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at hp
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp ht.le) ht.le

/-- Positivity on nonzero vertical vectors. -/
def Positive (α : TwoForm A X) (x : X) : Prop :=
  ∀ v : A, D A B f x v = 0 → v ≠ 0 → 0 < val α x ![v,Complex.I • v]

open Bochner.Line Bochner.Line.Atlas
variable (α : TwoForm A X)

include hf in
theorem positive_open (hα : SmoothTwo α) : IsOpen {x | Positive (B := B) f α x} := by
  have hr := smooth_of_complex (holomorphic_smooth hf)
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let c := chartAt A x
  let d := chartAt B (f x)
  let g := d ∘ f
  let k := g ∘ c.symm
  have hc : x ∈ c.source := mem_chart_source _ _
  have hd : f x ∈ d.source := mem_chart_source _ _
  have hi : ContMDiffOn IX IX ∞ c.symm c.target := contMDiffOn_chart_symm
  have hg (y : X) (hy : f y ∈ d.source) : ContMDiffAt IX IS ∞ g y :=
    (contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds hy)).comp y (hr y)
  have hk : ContDiffAt ℝ ∞ k (c x) :=
    contMDiffAt_iff_contDiffAt.mp ((hg x hd).comp_of_eq
      (hi.contMDiffAt (c.open_target.mem_nhds (c.map_source hc))) (c.left_inv hc))
  have hD (y : X) (hy : y ∈ c.source) (ht : f y ∈ d.source) (v : A) :
      fderiv ℝ k (c y) (D A A c y v) = D B B d (f y) (D A B f y v) := by
    have ha : ContMDiffAt IX IS ∞ g (c.symm (c y)) := by rw [c.left_inv hy]; exact hg _ ht
    have h := d_comp ha (hi.contMDiffAt (c.open_target.mem_nhds (c.map_source hy)))
    have ed : ContMDiffAt IS IS ∞ d (f y) :=
      contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds ht)
    have he := DFunLike.congr_fun (mfderiv_comp y (ed.mdifferentiableAt (by simp))
      ((hr y).mdifferentiableAt (by simp))) v
    change fderiv ℝ (g ∘ c.symm) _ _ = _
    rw [h,chart_inverse x y hy,c.left_inv hy]
    exact he
  have hP (y : X) (hy : y ∈ c.source) (v : A) :
      plot α c.symm (c y) ![D A A c y v,Complex.I • D A A c y v] =
        val α y ![v,Complex.I • v] := by
    have h₁ : ContMDiffAt IC IC ∞ c y := contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
    have h₂ : ContMDiffAt IX IX ∞ c y := contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy)
    have he : D A A c y (Complex.I • v) = Complex.I • D A A c y v :=
      complexJ_mfderiv (h₁.mdifferentiableAt (by simp)) (h₂.mdifferentiableAt (by simp)) v
    rw [← he,plot_eval,c.left_inv hy,chart_inverse x y hy,chart_inverse x y hy]
  let F := fun y => (fderiv ℝ k (c y),plot α c.symm (c y))
  have hF : ContinuousAt F x := by
    have h := (regularity_plot hα c.open_target hi).1.continuousOn.continuousAt
      (c.open_target.mem_nhds (c.map_source hc))
    exact (((hk.fderiv_right (m := ∞) (by simp)).continuousAt).comp
      (c.continuousAt hc)).prodMk_nhds (h.comp (c.continuousAt hc))
  have h₀ : test (F x) := by
    intro v hv hn
    have e := hD x hc hd v
    have p := hP x hc v
    rw [chart_center x] at p
    rw [chart_center x,chart_center (f x)] at e
    exact (hx v (e.symm.trans hv) hn).trans_eq p.symm
  filter_upwards [c.open_source.eventually_mem hc,
    hf.continuous.continuousAt.eventually (d.open_source.eventually_mem hd),
    hF.eventually (test_open.eventually_mem h₀)] with y hy hd' hp
  intro v hv hn
  rw [← hP y hy]
  apply hp
  · change fderiv ℝ k (c y) (D A A c y v) = 0
    rw [hD y hy hd',hv,map_zero]
  · intro h
    exact hn ((chart_inverse x y hy v).symm.trans (by rw [h,map_zero]))

include hf in
theorem fiber_open [CompactSpace X] [T2Space S] (hα : SmoothTwo α) :
    IsOpen {s | ∀ x, f x = s → Positive (B := B) f α x} := by
  let U := {x | Positive (B := B) f α x}
  have h : IsClosed (f '' Uᶜ) :=
    (((positive_open f hf α hα).isClosed_compl.isCompact).image hf.continuous).isClosed
  have e : {s | ∀ x, f x = s → Positive (B := B) f α x} = (f '' Uᶜ)ᶜ := by
    ext s
    constructor
    · rintro hs ⟨x,hx,he⟩
      exact hx (hs x he)
    · intro hs x hx
      by_contra hn
      exact hs ⟨x,hn,hx⟩
  rw [e]
  exact h.isOpen_compl

end NonlinearBKNMorphism.HarmonicMetric.CompactPositive
