import ComplexFiberBundle.Geometry.FlatBundles.FlatPrincipalDeckDescent

noncomputable section

open Set Filter Topology TopologicalSpace

namespace NzLean.HolomorphicConnections.FlatPrincipalDeckDescent

variable {ι B G : Type} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  (Z : FiberBundleCore ι B G)

theorem right_one (v : Z.TotalSpace) : actRight Z v 1 = v := by
  rcases v with ⟨b,a⟩
  exact congrArg (fun g : G => (⟨b,g⟩ : Z.TotalSpace)) (@mul_one G inferInstance a)

theorem right_assoc (v : Z.TotalSpace) (a b : G) :
    actRight Z (actRight Z v a) b = actRight Z v (a * b) :=
  congrArg (fun g : G => (⟨v.1,g⟩ : Z.TotalSpace)) (mul_assoc (fiberValue Z v) a b)

theorem right_injective (v : Z.TotalSpace) : Function.Injective (actRight Z v) := by
  intro a b h
  exact mul_left_cancel (show fiberValue Z v * a = fiberValue Z v * b from
    congrArg (fiberValue Z) h)

theorem right_proj (v : Z.TotalSpace) (a : G) :
    Z.proj (actRight Z v a) = Z.proj v := rfl

theorem difference_spec {v w : Z.TotalSpace} (h : Z.proj v = Z.proj w) :
    actRight Z v (difference Z v w) = w := by
  rcases v with ⟨b,a⟩
  rcases w with ⟨c,d⟩
  change b = c at h
  subst c
  exact congrArg (fun g : G => (⟨b,g⟩ : Z.TotalSpace))
    (@mul_inv_cancel_left G inferInstance a d)

theorem difference_right (v : Z.TotalSpace) (a : G) :
    difference Z v (actRight Z v a) = a :=
  inv_mul_cancel_left (fiberValue Z v) a

theorem difference_self (v : Z.TotalSpace) : difference Z v v = 1 :=
  inv_mul_cancel (fiberValue Z v)

theorem difference_mul (u v w : Z.TotalSpace) :
    difference Z u v * difference Z v w = difference Z u w := by
  unfold difference
  rw [mul_assoc,mul_inv_cancel_left]

theorem difference_actRight (u v : Z.TotalSpace) (a b : G) :
    difference Z (actRight Z u a) (actRight Z v b) = a⁻¹ * difference Z u v * b := by
  change (fiberValue Z u * a)⁻¹ * (fiberValue Z v * b) =
    a⁻¹ * ((fiberValue Z u)⁻¹ * fiberValue Z v) * b
  rw [mul_inv_rev]
  simp only [mul_assoc]

theorem right_label (hP : PrincipalChanges Z) (i : ι) (v : Z.TotalSpace)
    (h : Z.proj v ∈ Z.baseSet i) (g : G) :
    (Z.localTriv i (actRight Z v g)).2 = (Z.localTriv i v).2 * g :=
  hP (Z.indexAt v.1) i v.1 ⟨Z.mem_baseSet_at v.1,h⟩ (fiberValue Z v) g

theorem difference_chart (hP : PrincipalChanges Z) (i : ι)
    {v w : Z.TotalSpace} (h : Z.proj v = Z.proj w) (hi : Z.proj v ∈ Z.baseSet i) :
    difference Z v w = (Z.localTriv i v).2⁻¹ * (Z.localTriv i w).2 := by
  have he : (Z.localTriv i w).2 = (Z.localTriv i v).2 * difference Z v w :=
    (congrArg (fun z => (Z.localTriv i z).2) (difference_spec Z h)).symm.trans
      (right_label Z hP i v hi (difference Z v w))
  rw [he,inv_mul_cancel_left]

variable [IsTopologicalGroup G] (hP : PrincipalChanges Z) {X : Type} [TopologicalSpace X]

include hP in
/-- Two continuous lifts of the same map differ by a continuous group element.
The computation is local because fiberValue need not be continuous globally. -/
theorem continuous_difference (f h : C(X,Z.TotalSpace))
    (eq : ∀ x, Z.proj (f x) = Z.proj (h x)) :
    Continuous (fun x => difference Z (f x) (h x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let i := Z.indexAt (Z.proj (f x))
  have hi : Z.proj (f x) ∈ Z.baseSet i := Z.mem_baseSet_at _
  have hj : Z.proj (h x) ∈ Z.baseSet i := (eq x) ▸ hi
  let t := (Z.localTriv i).toOpenPartialHomeomorph
  have hf : ContinuousAt (fun y => Z.localTriv i (f y)) x :=
    (t.continuousAt (show f x ∈ t.source from hi)).comp f.continuous.continuousAt
  have hh : ContinuousAt (fun y => Z.localTriv i (h y)) x :=
    (t.continuousAt (show h x ∈ t.source from hj)).comp h.continuous.continuousAt
  have he : ∀ᶠ y in 𝓝 x, Z.proj (f y) ∈ Z.baseSet i :=
    f.continuous.continuousAt.eventually (t.open_source.eventually_mem hi)
  apply (hf.snd.inv.mul hh.snd).congr
  exact he.mono fun y hy => (difference_chart Z hP i (eq y) hy).symm

include hP in
/-- A varying right translation preserves continuity over an arbitrary domain. -/
theorem continuous_actRight (f : C(X,Z.TotalSpace)) (g : C(X,G)) :
    Continuous (fun x => actRight Z (f x) (g x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let i := Z.indexAt (Z.proj (f x))
  have hi : Z.proj (f x) ∈ Z.baseSet i := Z.mem_baseSet_at _
  let t := (Z.localTriv i).toOpenPartialHomeomorph
  have hf : ContinuousAt (fun y => Z.localTriv i (f y)) x :=
    (t.continuousAt (show f x ∈ t.source from hi)).comp f.continuous.continuousAt
  have he : ∀ᶠ y in 𝓝 x, Z.proj (f y) ∈ Z.baseSet i :=
    f.continuous.continuousAt.eventually (t.open_source.eventually_mem hi)
  refine (t.continuousAt_iff_continuousAt_comp_left ?_).mpr ?_
  · exact he
  · apply (hf.fst.prodMk (hf.snd.mul g.continuous.continuousAt)).congr
    exact he.mono fun y hy => Prod.ext rfl (right_label Z hP i (f y) hy (g y)).symm

include hP in
theorem continuous_actRight_joint :
    Continuous (fun p : Z.TotalSpace × G => actRight Z p.1 p.2) :=
  continuous_actRight Z hP ⟨Prod.fst,continuous_fst⟩ ⟨Prod.snd,continuous_snd⟩

include hP in
/-- The two continuous lifts determine a unique continuous comparison function. -/
theorem principalSectionComparison (f h : C(X,Z.TotalSpace))
    (eq : ∀ x, Z.proj (f x) = Z.proj (h x)) :
    ∃! g : C(X,G), ∀ x, actRight Z (f x) (g x) = h x := by
  refine ⟨⟨_,continuous_difference Z hP f h eq⟩,fun x => difference_spec Z (eq x),?_⟩
  intro g hg
  apply ContinuousMap.ext
  intro x
  exact right_injective Z (f x) ((hg x).trans (difference_spec Z (eq x)).symm)

end NzLean.HolomorphicConnections.FlatPrincipalDeckDescent
end
