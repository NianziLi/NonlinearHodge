import NonlinearBKNMorphism.Geometry.HarmonicMetric.BranchedProjection
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Connectedness of the compact parameter curve

The projection is open by base change from the squaring map of the
sphere. The zero of the meromorphic function has a singleton fiber.
Every nonempty clopen subset surjects onto the torus and must therefore
contain that same point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Branched

open Set Filter Examples DegreeChange
open scoped Manifold Topology Examples.Square

theorem squared_open : IsOpenMap squared := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p,hp,rfl⟩
  let e := chartAt ℂ p
  have he : e = affineChart ∨ e = inftyChart := chart_mem_atlas ℂ p
  have h : p ∈ e.source := mem_chart_source _ _
  let V := (fun z : ℂ => z ^ 2) '' (e '' (e.source ∩ U))
  have ho : IsOpen V := (Complex.isOpenQuotientMap_pow 2).isOpenMap _
    (e.isOpen_image_source_inter hU)
  have hm : e (squared p) ∈ V := by
    rw [(squared_value _ he _ h).2]
    exact ⟨_,⟨p,⟨h,hp⟩,rfl⟩,rfl⟩
  have hn := e.symm.image_mem_nhds
    (sphere_target e he (e (squared p))) (ho.mem_nhds hm)
  rw [e.left_inv (squared_value e he p h).1] at hn
  apply mem_of_superset hn
  rintro _ ⟨_,⟨_,⟨q,⟨hq,hq'⟩,rfl⟩,rfl⟩,rfl⟩
  refine ⟨q,hq',?_⟩
  exact (congrArg squared (e.left_inv hq)).symm.trans (squared_chart e he _)

theorem b_open : IsOpenMap b := by
  intro U hU
  obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨A,B,hA,hB,ha,hb,h⟩ := isOpen_prod_iff.mp hW (b x) (root x) hx
  have hc : Continuous meromorphicFunction := exists_function.choose_spec.1
  have hm : meromorphicFunction (b x) ∈ squared '' B := ⟨root x,hb,equation x⟩
  apply mem_of_superset ((hA.inter ((squared_open B hB).preimage hc)).mem_nhds ⟨ha,hm⟩)
  rintro s ⟨hs,w,hw,he⟩
  exact ⟨⟨(s,w),he⟩,h ⟨hs,hw⟩,rfl⟩

theorem b_clopen {U : Set Curve} (h : IsClopen U) : IsClopen (b '' U) := by
  let _ : IsClosed (Square.lattice : Set ℂ) := AddSubgroup.isClosed_of_discreteTopology
  exact ⟨(h.isClosed.isCompact.image b_smooth.continuous).isClosed,b_open _ h.isOpen⟩

theorem clopen_surjective {U : Set Curve} (h : IsClopen U) (hne : U.Nonempty) :
    b '' U = univ := by
  let _ : ConnectedSpace Square.Torus :=
    Square.covering.surjective.connectedSpace Square.covering.continuous
  exact (b_clopen h).eq_univ (hne.image b)

theorem b_surjective : Function.Surjective b := by
  obtain ⟨x,_⟩ := exists_zero
  have h := clopen_surjective (U := univ) isClopen_univ ⟨x,trivial⟩
  rw [image_univ] at h
  exact range_eq_univ.mp h

theorem unique_over_zero {x : Curve} (hx : root x = ↑(0:ℂ)) {y : Curve} (hy : b y = b x) :
    y = x := by
  apply Subtype.ext
  refine Prod.ext hy ?_
  change root y = root x
  have he : squared (root y) = squared (root x) := by rw [equation,hy,equation]
  rw [hx] at he ⊢
  generalize root y = w at *
  induction w using OnePoint.rec with
  | infty => exact ((OnePoint.coe_ne_infty _) he.symm).elim
  | coe z =>
    have h : z ^ 2 = (0:ℂ) ^ 2 := OnePoint.coe_injective he
    have h₀ : z = 0 := by simpa using h
    rw [h₀]

instance curveConnected : ConnectedSpace Curve := by
  obtain ⟨x,hx⟩ := exists_zero
  rw [connectedSpace_iff_clopen]
  refine ⟨⟨x⟩,fun U hU => ?_⟩
  have hx' (W : Set Curve) (h : IsClopen W) (hn : W.Nonempty) : x ∈ W := by
    have hm : b x ∈ b '' W := by rw [clopen_surjective h hn]; exact mem_univ _
    obtain ⟨y,hy,he⟩ := hm
    exact unique_over_zero hx he ▸ hy
  by_cases h : U.Nonempty
  · right
    apply eq_univ_of_forall
    intro y
    by_contra hy
    exact hx' Uᶜ hU.compl ⟨y,hy⟩ (hx' U hU h)
  · exact Or.inl (not_nonempty_iff_eq_empty.mp h)

end NonlinearBKNMorphism.Branched
