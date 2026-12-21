import NonlinearBKNMorphism.Geometry.Coupling.GlobalDescent
import NonlinearBKNMorphism.Geometry.Correspondence.HamiltonianDirection

/-!
# Descent for real smooth fiber bundles

For Lemma 4.8, a smooth trivialization supplies all local product data and
connectedness of the typical fiber propagates the descended forms. Vertical
nondegeneracy gives the horizontal lift by solving a linear equation on the
vertical tangent space. No complex structure on the bundle is needed for
the descent itself.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global.RealBundle

open Filter Set Subfibrations
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214

universe u v w z

variable {E F : Type u} {Z : Type v} {N : Type w} {Y : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace (E × F) Z]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
  [TopologicalSpace Y] [ChartedSpace F Y] {f : Z → N}
  (triv : ∀ s, ∃ (U : Set N) (e : OpenPartialHomeomorph Z (N × Y)),
    s ∈ U ∧ SmoothTrivialization (B := E) (V := F) f U e)

omit [IsManifold 𝓘(ℝ,E) ∞ N] in
private theorem fiber_inverse {U : Set N} {e : OpenPartialHomeomorph Z (N × Y)}
    (tr : SmoothTrivialization (B := E) (V := F) f U e)
    {s : N} (hs : s ∈ U) (y : Y) : f (e.symm (s,y)) = s := by
  have h : (s,y) ∈ e.target := by rw [tr.target_eq]; exact ⟨hs,trivial⟩
  rw [← tr.over_base _ (e.map_target h), e.right_inv h]

include triv in
omit [IsManifold 𝓘(ℝ,E) ∞ N] in
theorem connected_fiber [ConnectedSpace Y] (s : N) :
    ConnectedSpace {x : Z // f x = s} := by
  obtain ⟨U,e,hs,tr⟩ := triv s
  let g : Y → {x : Z // f x = s} := fun y => ⟨e.symm (s,y),fiber_inverse tr hs y⟩
  have hc : Continuous g := by
    apply Continuous.subtype_mk
    apply continuous_iff_continuousAt.mpr
    intro y
    have h : (s,y) ∈ e.target := by rw [tr.target_eq]; exact ⟨hs,trivial⟩
    exact (e.continuousAt_symm h).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hsur : Function.Surjective g := by
    intro x
    have h : x.val ∈ e.source := by rw [tr.source_eq,mem_preimage,x.property]; exact hs
    refine ⟨(e x.val).2,Subtype.ext ?_⟩
    change e.symm (s,(e x.val).2) = x.val
    have eq : (s,(e x.val).2) = e x.val :=
      Prod.ext ((tr.over_base _ h).trans x.property).symm rfl
    exact (congrArg e.symm eq).trans (e.left_inv h)
  exact hsur.connectedSpace hc

include triv

/-- The first factor of the local product coordinates recovers the smooth projection. -/
theorem smooth : ContMDiff 𝓘(ℝ,E × F) 𝓘(ℝ,E) ∞ f := by
  intro x
  obtain ⟨U,e,hs,tr⟩ := triv (f x)
  have hx : x ∈ e.source := by rw [tr.source_eq]; exact hs
  let a := chartAt E (e x).1
  let d := chartAt F (e x).2
  have ha : (e x).1 ∈ a.source := mem_chart_source _ _
  have hd : (e x).2 ∈ d.source := mem_chart_source _ _
  have hn := (e.continuousAt hx).preimage_mem_nhds
    ((a.open_source.prod d.open_source).mem_nhds
      (show e x ∈ a.source ×ˢ d.source from ⟨ha,hd⟩))
  have h₀ := ((ContinuousLinearMap.fst ℝ E F).contDiff.contMDiff _).comp x
    ((tr.forward_smooth (e x).1 (e x).2).contMDiffAt
      (inter_mem (e.open_source.mem_nhds hx) hn))
  have hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ a.symm a.target := contMDiffOn_chart_symm
  apply ((hi.contMDiffAt (a.open_target.mem_nhds (a.map_source ha))).comp x h₀
    (f := fun z => a (e z).1)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx, hn] with z hz h
  exact (tr.over_base z hz).symm.trans (a.left_inv h.1).symm

/-- Restrict the fiber chart to a connected ball. -/
theorem product_patch (s : N) (x : {x : Z // f x = s}) :
    ∃ c : Box (E × F) E F f s,
      ∀ᶠ y in 𝓝 x, ∃ z ∈ c.Df, c.lift z s = y.val := by
  obtain ⟨U,e,hs,tr⟩ := triv s
  let k := chartAt E s
  let y₀ := (e x.val).2
  let l := chartAt F y₀
  let O := k.target ∩ k.symm ⁻¹' U
  have ho : IsOpen O := k.continuousOn_symm.isOpen_inter_preimage k.open_target tr.open_base
  have hk : s ∈ k.source := mem_chart_source E s
  have hl : y₀ ∈ l.source := mem_chart_source F y₀
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp l.open_target (l y₀) (l.map_source hl)
  let Df := Metric.ball (l y₀) r
  have hm : l y₀ ∈ Df := Metric.mem_ball_self hr
  have src (y : {x : Z // f x = s}) : y.val ∈ e.source := by
    rw [tr.source_eq, mem_preimage, y.property]
    exact hs
  let c : Box (E × F) E F f s := {
    base := k.source ∩ U
    baseOpen := k.open_source.inter tr.open_base
    mem := ⟨hk,hs⟩
    O := O
    openO := ho
    k := k
    j := k.symm
    sectionMap := fun _ h => ⟨k.map_source h.1, by
      rw [mem_preimage,k.left_inv h.1]; exact h.2⟩
    sectionSmooth := (contMDiffOn_chart (I := 𝓘(ℝ,E)) (x := s)).mono inter_subset_left
    parametrization := (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) (x := s)).mono inter_subset_left
    right := fun _ h => k.left_inv h.1
    Df := Df
    openDf := Metric.isOpen_ball
    connected := (convex_ball _ _).isConnected ⟨_,hm⟩
    p := fun t => e.symm (k.symm t.1, l.symm t.2)
    smooth := (tr.inverse_smooth s y₀).mono (by
      intro t ht
      refine ⟨ht.1.1, hin ht.2, ?_⟩
      rw [tr.target_eq]
      exact ⟨ht.1.2,trivial⟩)
    projection := fun _ h => fiber_inverse tr h.1.2 _
  }
  refine ⟨c,?_⟩
  have hy : ContinuousAt (fun y : {x : Z // f x = s} => (e y.val).2) x :=
    ((e.continuousAt (src x)).comp continuousAt_subtype_val).snd
  have hz : ContinuousAt (fun y : {x : Z // f x = s} => l (e y.val).2) x :=
    (l.continuousAt hl).comp hy
  filter_upwards [hy.preimage_mem_nhds (l.open_source.mem_nhds hl),
    hz.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hm)] with y hy' hz'
  refine ⟨l (e y.val).2,hz',?_⟩
  change e.symm (k.symm (k s), l.symm (l (e y.val).2)) = y.val
  rw [k.left_inv hk, l.left_inv hy']
  have eq : (s,(e y.val).2) = e y.val :=
    Prod.ext ((tr.over_base _ (src y)).trans y.property).symm rfl
  exact (congrArg e.symm eq).trans (e.left_inv (src y))

/-- The submersion data for descent are consequences of local triviality. -/
theorem submersion [ConnectedSpace Y] : Submersion (E × F) E F f := by
  refine ⟨smooth triv, ?_, fun s => (connected_fiber triv s).toPreconnectedSpace,
    product_patch triv⟩
  intro s
  obtain ⟨U,e,hs,tr⟩ := triv s
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  exact ⟨e.symm (s,y), fiber_inverse tr hs y⟩


/-- Local sections passing through each point split the differential there. -/
theorem surjective_D (x : Z) : Function.Surjective (D (E × F) E f x) := by
  obtain ⟨c,hc⟩ := product_patch triv (f x) ⟨x,rfl⟩
  obtain ⟨z,hz,hx⟩ := hc.self_of_nhds
  have hs := c.baseOpen.mem_nhds c.mem
  have h := section_right (smooth triv)
    ((c.smooth_lift z hz).contMDiffAt hs) ((c.right_lift z hz).eventuallyEq_of_mem hs)
  change c.lift z (f x) = x at hx
  intro v
  refine ⟨D E (E × F) (c.lift z) (f x) v, ?_⟩
  have he := h v
  rw [hx] at he
  exact he

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {W₀ W₁ : Subfibrations.TwoForm (E × F) Z}

local notation "T" => E × F

/-- Descent given common horizontal lifts. -/
theorem same_connection [ConnectedSpace Y] (hs₀ : SmoothTwo W₀) (hs₁ : SmoothTwo W₁)
    (hc₀ : ClosedTwo W₀) (hc₁ : ClosedTwo W₁)
    (lift : ∀ x b, ∃ h, D T E f x h = b ∧ ∀ v, D T E f x v = 0 →
      val W₀ x ![h,v] = 0 ∧ val W₁ x ![h,v] = 0)
    (same : ∀ x u v, D T E f x u = 0 → D T E f x v = 0 →
      val W₀ x ![u,v] = val W₁ x ![u,v]) :
    ∃! η : Subfibrations.TwoForm E N, SmoothTwo η ∧ ClosedTwo η ∧
      W₁ - W₀ = pullTwo T f η :=
  Global.same_connection (submersion triv) hs₀ hs₁ hc₀ hc₁ lift same

variable
    (nondeg : ∀ x u, D (E × F) E f x u = 0 →
      (∀ v, D (E × F) E f x v = 0 → val W₀ x ![u,v] = 0) → u = 0)
    (common : ∀ x h, (∀ v, D (E × F) E f x v = 0 → val W₀ x ![h,v] = 0) ↔
      (∀ v, D (E × F) E f x v = 0 → val W₁ x ![h,v] = 0))
    (same : ∀ x u v, D (E × F) E f x u = 0 → D (E × F) E f x v = 0 →
      val W₀ x ![u,v] = val W₁ x ![u,v])

include nondeg common

/-- Orthogonal projection along the nondegenerate vertical subspace gives a
common horizontal lift when the two horizontal distributions agree. -/
theorem common_lift (x : Z) (b : E) :
    ∃ h, D T E f x h = b ∧ ∀ v, D T E f x v = 0 →
      val W₀ x ![h,v] = 0 ∧ val W₁ x ![h,v] = 0 := by
  obtain ⟨a,ha⟩ := surjective_D triv x b
  let K := LinearMap.ker (D T E f x).toLinearMap
  let A := Graphs.Hamiltonian.bilinear (val W₀ x)
  let L : K →ₗ[ℝ] Module.Dual ℝ K := A.compl₁₂ K.subtype K.subtype
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    apply Subtype.ext
    exact nondeg x u.val u.property fun v hv => DFunLike.congr_fun hu (⟨v,hv⟩ : K)
  have hj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq] : Module.finrank ℝ K = Module.finrank ℝ (Module.Dual ℝ K))).mp hi
  obtain ⟨u,hu⟩ := hj ((A a).comp K.subtype)
  have h₀ (v : T) (hv : D T E f x v = 0) : val W₀ x ![a - u.val,v] = 0 := by
    change A (a - u.val) v = 0
    have he : A u.val v = A a v := DFunLike.congr_fun hu (⟨v,hv⟩ : K)
    rw [map_sub, LinearMap.sub_apply, he, sub_self]
  refine ⟨a - u.val, ?_, fun v hv => ⟨h₀ v hv, (common x _).mp h₀ v hv⟩⟩
  rw [map_sub, ha, show D T E f x u.val = 0 from u.property, sub_zero]

variable [ConnectedSpace Y]
include same

/-- Lemma 4.8 for a real smooth bundle with connected fibers. Equality of
the vertical restrictions makes nondegeneracy of just one of them sufficient. -/
theorem symplectic_descent (hs₀ : SmoothTwo W₀) (hs₁ : SmoothTwo W₁)
    (hc₀ : ClosedTwo W₀) (hc₁ : ClosedTwo W₁) :
    ∃! η : Subfibrations.TwoForm E N, SmoothTwo η ∧ ClosedTwo η ∧
      W₁ - W₀ = pullTwo T f η :=
  same_connection triv hs₀ hs₁ hc₀ hc₁ (common_lift triv nondeg common) same

/-- The descended form is of type (1,1) when the two extensions have this
type and the bundle map intertwines the almost complex structures. -/
theorem symplectic_descent_type (hs₀ : SmoothTwo W₀) (hs₁ : SmoothTwo W₁)
    (hc₀ : ClosedTwo W₀) (hc₁ : ClosedTwo W₁)
    {I : AlmostComplex T Z} {J : AlmostComplex E N} (hol : PseudoHolomorphic I J f)
    (t₀ : TypeEleven I W₀) (t₁ : TypeEleven I W₁) :
    ∃! η : Subfibrations.TwoForm E N, SmoothTwo η ∧ ClosedTwo η ∧
      W₁ - W₀ = pullTwo T f η ∧ TypeEleven J η := by
  obtain ⟨η,⟨hs,hc,hη⟩,hu⟩ := symplectic_descent triv nondeg common same hs₀ hs₁ hc₀ hc₁
  exact ⟨η,⟨hs,hc,hη,type_eleven_difference (smooth triv) (submersion triv).sections hol t₀ t₁ hη⟩,
    fun ζ hζ => hu ζ ⟨hζ.1,hζ.2.1,hζ.2.2.1⟩⟩

end NonlinearBKNMorphism.Coupling.Global.RealBundle
