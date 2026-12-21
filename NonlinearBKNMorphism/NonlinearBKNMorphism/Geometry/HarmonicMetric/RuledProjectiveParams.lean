import NonlinearBKNMorphism.Geometry.HarmonicMetric.RuledProjectiveHolomorphic

/-!
# Joint holomorphicity in homogeneous coordinates

Both local affine parametrizations and the map from all nonzero
columns are holomorphic. The projection to the product base is
holomorphic in the same complex manifold structure.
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
local notation "P" => (ModelWithCorners.prod J J)
local notation "V" => (ModelWithCorners.prod P 𝓘(ℂ,F))
local notation "W" => (ModelWithCorners.prod P J)

theorem project_hol_of_le {n : ℕ∞ω} [IsManifold J n S] (hn : n ≤ ∞)
    (i s : S) (hi : s ∈ A.U i) (z : ℂ) {v : F} (hv : v ≠ 0) :
    ContMDiffAt V K n (fun p : (S × ℂ) × F => A.project i p.1.1 p.1.2 p.2) ((s,z),v) := by
  let p := ((s,z),v)
  obtain ⟨b,hb⟩ := Twisted.coord_cover (ray v)
  have hd := (ray_mem b hv).mp hb
  let ρ := fun u : F => den (!b) u / den b u
  let g := fun q : (S × ℂ) × F => ((chartAt ℂ s q.1.1,q.1.2),ρ q.2)
  have h₁ : ContMDiffAt V P n Prod.fst p := contMDiffAt_fst
  have h₂ : ContMDiffAt V 𝓘(ℂ,F) n Prod.snd p := contMDiffAt_snd
  have hc : ContMDiffAt J J n (chartAt ℂ s) s :=
    contMDiffOn_chart.contMDiffAt ((chartAt ℂ s).open_source.mem_nhds (mem_chart_source _ _))
  have hD (e : Bool) : ContDiffAt ℂ n (den e) v := by
    cases e
    · exact contDiffAt_snd
    · exact contDiffAt_fst
  have hr : ContMDiffAt V J n (fun q => ρ q.2) p :=
    ((hD (!b)).div (hD b) hd).comp_contMDiffAt h₂
  have hg : ContMDiffAt V K n g p := ((hc.comp p h₁.fst).prodMk_space h₁.snd).prodMk_space hr
  have ht : g p ∈ (A.localChart i s z b).target := A.chart_center i s hi z b (ρ v)
  have ha := A.projective_manifold hn
  have hs : ContMDiffAt K K n (A.localChart i s z b).symm (g p) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (A.chart_mem i s z b)) ht
  apply (hs.comp p hg).congr_of_eventuallyEq
  filter_upwards [h₁.fst.continuousAt.eventually ((A.isOpen i).eventually_mem hi),
    h₁.fst.continuousAt.eventually ((chartAt ℂ s).open_source.eventually_mem (mem_chart_source _ _)),
    h₁.snd.continuousAt.eventually ((Square.chart z).open_target.eventually_mem (center_mem z)),
    h₂.continuousAt.eventually (eventually_ne_nhds hv),
    h₂.continuousAt.eventually ((hD b).continuousAt.eventually_ne hd)]
      with q hq hu hz hqv hdb
  have hm : (Twisted.coord b).symm (ρ q.2) = ray q.2 :=
    (congrArg (Twisted.coord b).symm (ray_coord b q.2).symm).trans
      ((Twisted.coord b).left_inv ((ray_mem b hqv).mpr hdb))
  change A.project i q.1.1 q.1.2 q.2 = (A.localChart i s z b).symm (g q)
  rw [A.symm_product (i,z) s b]
  change _ = (A.product (i,z)).symm (((chartAt ℂ s).symm (chartAt ℂ s q.1.1),Square.π q.1.2),
    ray (col b (ρ q.2)))
  rw [ray_col,hm,(chartAt ℂ s).left_inv hu,A.project_in_frame i _ hq z _ hz hqv]

theorem project_hol [IsManifold J ∞ S] (i s : S) (hi : s ∈ A.U i)
    (z : ℂ) {v : F} (hv : v ≠ 0) :
    ContMDiffAt V K ∞ (fun p : (S × ℂ) × F => A.project i p.1.1 p.1.2 p.2) ((s,z),v) :=
  A.project_hol_of_le le_rfl i s hi z hv

theorem project_hol_one [IsManifold J 1 S] (i s : S) (hi : s ∈ A.U i)
    (z : ℂ) {v : F} (hv : v ≠ 0) :
    ContMDiffAt V K 1 (fun p : (S × ℂ) × F => A.project i p.1.1 p.1.2 p.2) ((s,z),v) :=
  A.project_hol_of_le (by simp) i s hi z hv

theorem col_hol_of_le {n : ℕ∞ω} [IsManifold J n S] (hn : n ≤ ∞)
    (i s : S) (hi : s ∈ A.U i) (z : ℂ) (b : Bool) (w : ℂ) :
    ContMDiffAt W K n (fun p : (S × ℂ) × ℂ => A.project i p.1.1 p.1.2 (col b p.2)) ((s,z),w) := by
  have hc : ContDiffAt ℂ n (col b) w := by cases b <;> unfold col <;> fun_prop
  have h₁ : ContMDiffAt W P n Prod.fst ((s,z),w) := contMDiffAt_fst
  have h₂ : ContMDiffAt W J n Prod.snd ((s,z),w) := contMDiffAt_snd
  have hh := (A.project_hol_of_le hn i s hi z (col_ne b w)).comp ((s,z),w)
    (h₁.prodMk (hc.comp_contMDiffAt h₂))
  exact hh

theorem affine_hol [IsManifold J ∞ S] (i s : S) (hi : s ∈ A.U i) (z w : ℂ) :
    ContMDiffAt W K ∞ (fun p : (S × ℂ) × ℂ => A.project i p.1.1 p.1.2 (p.2,1)) ((s,z),w) :=
  A.col_hol_of_le le_rfl i s hi z false w

theorem infty_hol [IsManifold J ∞ S] (i s : S) (hi : s ∈ A.U i) (z w : ℂ) :
    ContMDiffAt W K ∞ (fun p : (S × ℂ) × ℂ => A.project i p.1.1 p.1.2 (1,p.2)) ((s,z),w) :=
  A.col_hol_of_le le_rfl i s hi z true w

theorem proj_hol_of_le {n : ℕ∞ω} [IsManifold J n S] (hn : n ≤ ∞) :
    ContMDiff K P n A.proj := by
  intro p
  obtain ⟨i,s,a,b,hp⟩ := A.chart_cover p
  let e := A.localChart i s a b
  have ha := A.projective_manifold hn
  have h : ContMDiffAt K K n e p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (A.chart_mem i s a b)) hp
  have he := chartBase_hol hn s ((A.chart_target i s a b (e p)).mp (e.map_source hp)).1
  apply (he.comp p h).congr_of_eventuallyEq
  filter_upwards [e.open_source.eventually_mem hp] with q hq
  have hm := congrArg A.proj (e.left_inv hq).symm
  change _ = A.proj ((A.localChart i s a b).symm (e q)) at hm
  rw [A.symm_product (i,a) s b] at hm
  exact hm

theorem proj_hol [IsManifold J ∞ S] : ContMDiff K P ∞ A.proj := A.proj_hol_of_le le_rfl

end Atlas
end NonlinearBKNMorphism.Polarized.Jumping.Ruled
