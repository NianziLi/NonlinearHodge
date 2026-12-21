import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveCharts

/-!
# The complex manifold structure of the ruled family

On a common chart domain the change of coordinates consists of the
two base changes and a ratio of the entries of a holomorphic column.
The denominator is nonzero precisely on the chosen target chart.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Jumping.Ruled

open Filter Set Topology Examples DegreeChange
open scoped Manifold ContDiff NonlinearBKNMorphism.Examples.Square

local notation "J" => 𝓘(ℂ,ℂ)
local notation "F" => (ℂ × ℂ)

local notation "M" => ((ℂ × ℂ) × ℂ)
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Atlas
variable (A : Atlas S)


local notation "K" => 𝓘(ℂ,M)
local notation "P" => (ModelWithCorners.prod 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ))

def chartBase (s : S) (x : M) : S × Square.Torus :=
  ((chartAt ℂ s).symm x.1.1,Square.π x.1.2)

def chartColumn (i j : S × ℂ) (s : S) (b : Bool) (x : M) : F :=
  A.matrix i j (chartBase s x) (col b x.2)

theorem symm_product (i : S × ℂ) (s : S) (b : Bool) (x : M) :
    (A.localChart i.1 s i.2 b).symm x =
      (A.product i).symm (chartBase s x,ray (col b x.2)) := by
  change (A.product i).symm (((chartAt ℂ s).symm x.1.1,(Square.chart i.2).symm x.1.2),
    (Twisted.coord b).symm x.2) = _
  rw [Square.chart_symm,ray_col]
  rfl

theorem base_domain (i : S × ℂ) (s : S) (b : Bool) {x : M}
    (h : x ∈ (A.localChart i.1 s i.2 b).target) : chartBase s x ∈ A.domain i := by
  obtain ⟨_,hz,hi⟩ := (A.chart_target _ _ _ _ _).mp h
  exact ⟨hi,projection_mem hz⟩

theorem column_product (i j : S × ℂ) (s : S) (b : Bool) {x : M}
    (hi : chartBase s x ∈ A.domain i) (hj : chartBase s x ∈ A.domain j) :
    A.product j ((A.localChart i.1 s i.2 b).symm x) =
      (chartBase s x,ray (A.chartColumn i j s b x)) := by
  rw [A.symm_product i s b,A.product_change i j hi hj,act_ray _ (col_ne b x.2)]
  rfl

theorem transition_formula (i j : S × ℂ) (s t : S) (b d : Bool) {x : M}
    (hi : chartBase s x ∈ A.domain i) (hj : chartBase s x ∈ A.domain j) :
    A.localChart j.1 t j.2 d ((A.localChart i.1 s i.2 b).symm x) =
      ((chartAt ℂ t (chartBase s x).1, Square.chart j.2 (chartBase s x).2),
        den (!d) (A.chartColumn i j s b x) / den d (A.chartColumn i j s b x)) := by
  change (((chartAt ℂ t).prod (Square.chart j.2)).prod (Twisted.coord d))
      (A.product j ((A.localChart i.1 s i.2 b).symm x)) = _
  rw [A.column_product i j s b hi hj,← ray_coord]
  rfl

theorem chartBase_hol {n : ℕ∞ω} [IsManifold J n S] (hn : n ≤ ∞) (s : S)
    {x : M} (hx : x.1.1 ∈ (chartAt ℂ s).target) :
    ContMDiffAt K P n (chartBase s) x := by
  have h₁ : ContDiffAt ℂ n (fun y : M => y.1.1) x := contDiffAt_fst.comp x contDiffAt_fst
  have h₂ : ContDiffAt ℂ n (fun y : M => y.1.2) x := contDiffAt_snd.comp x contDiffAt_fst
  have h : ContMDiffAt J J n (chartAt ℂ s).symm x.1.1 :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ s).open_target.mem_nhds hx)
  exact (h.comp x h₁.contMDiffAt).prodMk (((projection_hol _).of_le hn).comp x h₂.contMDiffAt)

theorem chartColumn_hol {n : ℕ∞ω} [IsManifold J n S] (hn : n ≤ ∞)
    (i j : S × ℂ) (s : S) (b : Bool) {x : M}
    (hx : x.1.1 ∈ (chartAt ℂ s).target) (hi : chartBase s x ∈ A.domain i)
    (hj : chartBase s x ∈ A.domain j) : ContDiffAt ℂ n (A.chartColumn i j s b) x := by
  have hc : ContDiffAt ℂ n (fun y : M => col b y.2) x := by
    cases b <;> unfold col <;> fun_prop
  exact ((((A.matrix_hol i j hi hj).of_le hn).comp x (chartBase_hol hn s hx)).contDiffAt).clm_apply hc

theorem projective_compatible {n : ℕ∞ω} [IsManifold J n S] (hn : n ≤ ∞)
    (i j : S × ℂ) (s t : S) (b d : Bool) {x : M}
    (hx : x ∈ (A.localChart i.1 s i.2 b).target)
    (hy : (A.localChart i.1 s i.2 b).symm x ∈ (A.localChart j.1 t j.2 d).source) :
    ContDiffAt ℂ n (A.localChart j.1 t j.2 d ∘ (A.localChart i.1 s i.2 b).symm) x := by
  have hi := A.base_domain i s b hx
  have hj : chartBase s x ∈ A.domain j := by
    have hp := ((A.chart_source _ _ _ _ _).mp hy).1
    rw [A.symm_product i s b] at hp
    exact hp
  have ht : (chartBase s x).1 ∈ (chartAt ℂ t).source := by
    have hp := ((A.chart_source _ _ _ _ _).mp hy).2.1.1
    rw [A.symm_product i s b] at hp
    exact hp
  have hd : den d (A.chartColumn i j s b x) ≠ 0 := by
    have hp := ((A.chart_source _ _ _ _ _).mp hy).2.2
    rw [A.column_product i j s b hi hj] at hp
    exact (ray_mem d ((map_ne_zero_iff _ (A.matrix_oneToOne i j hi hj)).mpr (col_ne b x.2))).mp hp
  have hx' := ((A.chart_target _ _ _ _ _).mp hx).1
  have hg := chartBase_hol hn s hx'
  have hc := A.chartColumn_hol hn i j s b hx' hi hj
  have hD (e : Bool) : ContDiffAt ℂ n (fun y => den e (A.chartColumn i j s b y)) x := by
    cases e
    · exact hc.snd
    · exact hc.fst
  have h₁ : ContMDiffAt J J n (chartAt ℂ t) (chartBase s x).1 :=
    contMDiffOn_chart.contMDiffAt ((chartAt ℂ t).open_source.mem_nhds ht)
  have h₂ := (chart_hol j.2 hj.2).of_le hn
  apply ((((h₁.comp x hg.fst).contDiffAt).prodMk ((h₂.comp x hg.snd).contDiffAt)).prodMk
    ((hD (!d)).div (hD d) hd)).congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually ((A.domain_open i).eventually_mem hi),
    hg.continuousAt.eventually ((A.domain_open j).eventually_mem hj)] with y hyi hyj
  exact A.transition_formula i j s t b d hyi hyj

theorem projective_manifold {n : ℕ∞ω} [IsManifold J n S] (hn : n ≤ ∞) :
    IsManifold K n A.Projective := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i,s,a,b,rfl⟩ ⟨j,t,c,d,rfl⟩ x hx
  exact (A.projective_compatible hn (i,a) (j,c) s t b d hx.1.1 hx.1.2).contDiffWithinAt

instance projectiveSmooth [IsManifold J ∞ S] : IsManifold K ∞ A.Projective :=
  A.projective_manifold le_rfl

instance projectiveComplex [IsManifold J 1 S] : IsManifold K 1 A.Projective :=
  A.projective_manifold (by simp)

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
