import ComplexFiberBundle.Geometry.WeilCriterion.WeilProductCharts
noncomputable section
open TopologicalSpace Topology Filter
open scoped Manifold ContDiff Classical
open NonlinearHodge.PaperGeometry
open CoverDolbeault AdaptedFrames FlatCharts
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau
open NzLean.HolomorphicConnections.AssociatedLiftChartChange
namespace NonlinearHodge.PaperGeometry.Weil.Associated
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
local notation "IC" => 𝓘(ℂ,ℂ)
local notation "J(" M ")" => 𝓘(ℂ, ComplexManifold.model M)
local notation "I(" V ")" => 𝓘(ℂ, V)
variable {B G Y Total : ComplexManifold.{0}} [Group G.carrier]
    [MulAction G.carrier Y.carrier] [ChartedSpace ℂ B.carrier]
    {κ X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] {f : X → B.carrier} {U : OpenCover X (κ × Y.carrier)}
    {k : Atlas (E := E) (B := ℂ) f U Y.model}
    {O : κ → Opens B.carrier} {g : κ → κ → B.carrier → G.carrier}
    {change : κ → κ → B.carrier → ℂ →L[ℂ] ℂ}
    {e : Remak.CurveFrames O change}
namespace ProductAtlas
variable (D : ProductAtlas k e g) {i j : κ} {c d y : Y.carrier} {x : X} {s : B.carrier}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [Module (MonoidAlgebra ℂ G.carrier) P] {shift : κ → κ → B.carrier → ℂ → P}
    (bundle : PrincipalGeometry Total B G) (frames : bundle.FormCoordinates O g change shift)
    (gHol : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j))
    (law : CurveShiftLaw bundle frames e) (A : Joint G Y)

omit [Group G.carrier] in
theorem localGroup (i j : κ) (hi : s ∈ O i) (hj : s ∈ O j)
    (hg : ∀ i j, MDifferentiableOn IC J(G) (g i j) (O i ∩ O j)) :
    MDifferentiableAt IC J(G) (g i j) s :=
  (hg i j).mdifferentiableAt (((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩)

include A gHol law in
theorem movingGroup (hi : s ∈ O i) (hj : s ∈ O j) (y : Y.carrier) (v : ℂ) :
    td J(G) J(Y) (fun t : G.carrier => t • y) (g i j s)
      (td IC J(G) (g i j) s (td IC IC (e.chart i).symm (e.chart i s) v)) =
      (velocity A (frames.lieFrame (shift i j s v))).val (g i j s • y) := by
  let r := fun t => g i j t * (g i j s)⁻¹
  have he : (fun t : G.carrier => t • (g i j s • y)) ∘ r =
      (fun t : G.carrier => t • y) ∘ g i j := by
    funext t
    simp only [Function.comp_apply,r,mul_smul,inv_smul_smul]
  have hg := localGroup i j hi hj gHol
  have hr : MDifferentiableAt IC J(G) r s :=
    (bundle.rightMultiplication_holomorphic _ _).comp s hg
  have h1 : r s = 1 := mul_inv_cancel _
  let u := td IC IC (e.chart i).symm (e.chart i s) v
  have h := td_comp hr (A.orbit (g i j s • y) (r s)) u
  rw [he,td_comp hg (A.orbit y (g i j s)),h1] at h
  rw [velocity_apply,law i j s hi hj]
  exact h

include A gHol in
theorem read_change (hi : f x ∈ O i) (hj : f x ∈ O j) (u : E) :
    td I(E) J(Y) (D.read j) x u =
      td J(G) J(Y) (fun t : G.carrier => t • D.read i x) (g i j (f x))
        (td IC J(G) (g i j) (f x) (td I(E) IC f x u)) +
      td J(Y) J(Y) (fun y : Y.carrier => g i j (f x) • y) (D.read i x)
        (td I(E) J(Y) (D.read i) x u) := by
  let F := fun z : G.carrier × Y.carrier => z.1 • z.2
  have he : D.read j =ᶠ[𝓝 x] F ∘ (fun t => ((g i j ∘ f) t,D.read i t)) := by
    filter_upwards [(k.holomorphic x).continuousAt.preimage_mem_nhds
      (((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩)] with t ht
    exact D.transition i j _ ht.1 ht.2
  have hg := localGroup i j hi hj gHol
  have h := hg.comp x (k.holomorphic x)
  have l := D.readHol hi
  have q : MDifferentiableAt (J(G).prod J(Y)) J(Y) F ((g i j ∘ f) x,D.read i x) := A _
  rw [td_congr _ _ he,td_comp (h.prodMk l) q,td_pair h l,td_split q,td_comp (k.holomorphic x) hg]
  rfl

include A gHol law in
theorem coordinate_change (hi : x ∈ U.U (i,c)) (hj : x ∈ U.U (j,d)) (v : ℂ) (w : Y.model) :
    (k.totalD (j,d) ⟨x,hj⟩ ((k.totalD (i,c) ⟨x,hi⟩).symm
      (v,td J(Y) J(Y) (frame Y c) (D.read i x) w))).2 =
    td J(Y) J(Y) (frame Y d) (D.read j x)
      ((velocity A (frames.lieFrame (shift i j (f x) v))).val (D.read j x) +
        td J(Y) J(Y) (fun y : Y.carrier => g i j (f x) • y) (D.read i x) w) := by
  have a := ((D.domain i c x).mp hi).1
  have b := ((D.domain j d x).mp hj).1
  rw [D.vertical hj,D.read_change gHol A a b,D.read_inverse hi,D.base_projection hi,
    movingGroup bundle frames gHol law A a b,D.transition i j x a b]

end ProductAtlas
end NonlinearHodge.PaperGeometry.Weil.Associated
