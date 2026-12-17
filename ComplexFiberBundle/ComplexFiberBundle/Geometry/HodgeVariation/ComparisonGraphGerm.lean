import ComplexFiberBundle.Geometry.HodgeVariation.ChartGraphRead
import ComplexFiberBundle.Geometry.HodgeVariation.ReverseGraphInverse

noncomputable section
open Set Filter
open scoped Topology Classical ContDiff
open NonlinearHodge.PaperGeometry.MultiComplexRegularity
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {X Y U B : Type*} [TopologicalSpace U] [TopologicalSpace B]
    {r : Plots X} {s : Plots Y} {M : ComplexBase U} {N : ComplexBase B}
    {p : X → U} {q : Y → B} {φ : U → B} {H : X → Y} {G : Y → U → X}

variable {A : GeometricChart r} {C : GeometricChart s} {x : A.D.Pts} {y : C.D.Pts}
    {P : Coord A.D.dim → Coord (M.dim (p (A.c x)))}
    {Q : Coord C.D.dim → Coord (N.dim (q (C.c y)))}

structure PairInverse (p : X → U) (q : Y → B) (φ : U → B) (H : X → Y) (G : Y → U → X) :
    Prop where
  projects : ∀ z, q (H z) = φ (p z)
  left : ∀ z, G (H z) (p z) = z
  right : ∀ b a, q b = φ a → H (G b a) = b ∧ p (G b a) = a

theorem comparison_germ (hr : ParamStable r) (hs : ParamStable s)
    (hp : ProjectionAt p M A x P) (hq : ProjectionAt q N C y Q)
    (hφ : ComplexBase.Hol M N φ) (hh : PairInverse p q φ H G)
    (hH : VerticalRead r s p H) (hG : GraphRead r s M q φ G) (hxy : H (A.c x) = C.c y) :
    ∃ J : Coord A.D.dim → Coord C.D.dim, J x.val = y.val ∧ AnalyticAt ℂ J x.val ∧
      ∀ᶠ z in 𝓝 x.val, J z ∈ C.D.region ∧ coord C y (J z) = H (coord A x z) := by
  have cy : q (C.c y) = φ (p (A.c x)) := by rw [← hxy,hh.projects]
  have cg : G (C.c y) (p (A.c x)) = A.c x := by rw [← hxy,hh.left]
  let e := M.c (p (A.c x))
  let f := Twist M N φ (p (A.c x)) (q (C.c y))
  obtain ⟨df,he,hc,_⟩ := twist_data hp hq hφ cy
  obtain ⟨K,k₀,dk,hk⟩ := vertical_ambient hs hp hH hxy
  obtain ⟨L,l₀,dl,hl⟩ := graph_ambient hr hp hq hφ cy hG cg
  have tl : Tendsto L (𝓝 (y.val,P x.val)) (𝓝 x.val) := by
    simpa only [ContinuousAt,l₀] using dl.continuousAt
  have tk : Tendsto K (𝓝 x.val) (𝓝 y.val) := by rw [← k₀]; exact dk.continuousAt
  have projects : ∀ᶠ z in 𝓝 (y.val,P x.val), Q z.1 = f z.2 → P (L z) = z.2 := by
    filter_upwards [hl,tl.eventually hp.near] with z hz ht
    intro h
    obtain ⟨_,eq,eq',ht'⟩ := hz h
    change coord A x (L z) = _ at eq
    rw [ht.2.2,eq,(hh.right _ _ eq').2]
    exact e.right_inv ht'
  have ti : Tendsto (fun z => (K z,P x.val)) (𝓝 x.val) (𝓝 (y.val,P x.val)) :=
    tk.prodMk_nhds tendsto_const_nhds
  have left : ∀ᶠ z in 𝓝 x.val, P z = P x.val →
      L (K z,P x.val) = z ∧ Q (K z) = Q y.val := by
    filter_upwards [hk,hp.near,hp.level,tk.eventually hq.level,ti.eventually hl]
      with z h₁ h₂ h₃ h₄ h₅
    intro h
    have kv := (h₁ h).2
    have hv := h₃.mp h
    have qk : Q (K z) = Q y.val := h₄.mpr (by rw [kv,hh.projects,hv,cy])
    obtain ⟨hm,hb,_,_⟩ := h₅ (qk.trans he)
    refine ⟨coord_unique hm h₂.1 (x := x) ?_,qk⟩
    exact hb.trans (by
      change G (coord C y (K z)) (e.symm (P x.val)) = _
      rw [kv,hc,← hv,hh.left])
  have tj : Tendsto (fun z => (z,P x.val)) (𝓝 y.val) (𝓝 (y.val,P x.val)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have right : ∀ᶠ z in 𝓝 y.val, Q z = Q y.val → K (L (z,P x.val)) = z := by
    filter_upwards [tj.eventually hl,tj.eventually projects,(tl.comp tj).eventually hk,
      hq.near] with z h₁ h₂ h₃ h₄
    intro h
    obtain ⟨_,hb,hb',_⟩ := h₁ (h.trans he)
    obtain ⟨hm,hk'⟩ := h₃ (h₂ (h.trans he))
    exact coord_unique hm h₄.1 (x := y) (hk'.trans
      ((congrArg H hb).trans (hh.right _ _ hb').1))
  obtain ⟨J,j₀,dj,hj⟩ := reverse_graph hp.1 hp.2.1 hq.1 hq.2.1 df he dl dk k₀ l₀
    projects left right
  have tj' : Tendsto J (𝓝 x.val) (𝓝 y.val) := by rw [← j₀]; exact dj.continuousAt
  have tu := tj'.prodMk_nhds hp.1.continuousAt.tendsto
  refine ⟨J,j₀,dj,?_⟩
  filter_upwards [hj,tu.eventually hl,tj'.eventually hq.near] with z hz hz' hz''
  obtain ⟨_,h₁,h₂,_⟩ := hz' hz.1
  exact ⟨hz''.1,((congrArg H ((congrArg (coord A x) hz.2.symm).trans h₁)).trans
    (hh.right _ _ h₂).1).symm⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Unramified
end
