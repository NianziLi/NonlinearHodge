import ComplexFiberBundle.Geometry.HodgeVariation.SmoothGaugeBox

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.Box

set_option maxHeartbeats 2400000

variable {B S P E G κ η ι Z : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [TopologicalSpace S] [TopologicalSpace P] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {D : Charts S (Fin 2 → ℝ) κ} {A : Atlas P E S G ι} {H : Charts G Z η} {s : S}

variable (R : Box B A D H s)

theorem toCoord_spec {q : B × E} (hq : q ∈ R.domain) :
    R.toCoord q ∈ R.image ∧ R.fromCoord (R.toCoord q) = q := by
  rcases q with ⟨b,y⟩
  let p := (A.c R.i).symm y
  let x := A.π p
  let g := R.M (x,b) * R.C.ρ p
  change y ∈ (A.c R.i).target ∧ x ∈ R.C.V ∧ (b,x) ∈ R.L.c.source ∧
    (x,b) ∈ R.W ∧ g ∈ (H.c R.j).source at hq
  obtain ⟨hy,hx,hl,hw,hg⟩ := hq
  have h₁ : (b,(R.L.c (b,x)).2) = R.L.c (b,x) := Prod.ext (R.L.first _ hl).symm rfl
  have h₂ : (R.L.c.symm (b,(R.L.c (b,x)).2)).2 = x := by
    rw [h₁,R.L.c.left_inv hl]
  have h₃ : A.R ((R.M (x,b))⁻¹ * (H.c R.j).symm (H.c R.j g)) (R.C.σ x) = p := by
    rw [(H.c R.j).left_inv hg]
    unfold g
    rw [inv_mul_cancel_left]
    exact R.C.trivial p hx
  change (b,(R.L.c (b,x)).2,H.c R.j g) ∈ R.image ∧
    R.fromCoord (b,(R.L.c (b,x)).2,H.c R.j g) = (b,y)
  constructor
  · simp only [image,mem_ofPred_eq,h₂,h₃]
    exact ⟨h₁.symm ▸ R.L.c.map_source hl,(H.c R.j).map_source hg,hx,hw,(A.c R.i).map_target hy⟩
  · simp only [fromCoord,h₂,h₃,p,(A.c R.i).right_inv hy]

theorem fromCoord_spec {q : B × ℂ × Z} (hq : q ∈ R.image) :
    R.fromCoord q ∈ R.domain ∧ R.toCoord (R.fromCoord q) = q := by
  rcases q with ⟨b,z,w⟩
  let x := (R.L.c.symm (b,z)).2
  let g := (R.M (x,b))⁻¹ * (H.c R.j).symm w
  let p := A.R g (R.C.σ x)
  change (b,z) ∈ R.L.c.target ∧ w ∈ (H.c R.j).target ∧ x ∈ R.C.V ∧
    (x,b) ∈ R.W ∧ p ∈ (A.c R.i).source at hq
  obtain ⟨hl,hw,hx,hm,hp⟩ := hq
  have h₁ : (b,x) = R.L.c.symm (b,z) := by
    have ht := R.L.first _ (R.L.c.map_target hl)
    rw [R.L.c.right_inv hl] at ht
    exact Prod.ext ht rfl
  have h₂ : A.π p = x :=
    ((A.fibers (R.C.σ x) p).mpr ⟨g,rfl⟩).symm.trans (R.C.projects x hx)
  have h₃ : R.M (x,b) * R.C.ρ p = (H.c R.j).symm w := by
    unfold p g
    rw [R.C.inverse x hx,mul_inv_cancel_left]
  have h₄ : R.L.c (b,x) = (b,z) := by rw [h₁,R.L.c.right_inv hl]
  change (b,A.c R.i p) ∈ R.domain ∧ R.toCoord (b,A.c R.i p) = (b,z,w)
  constructor
  · simp only [domain,mem_ofPred_eq,(A.c R.i).left_inv hp,h₂,h₃]
    exact ⟨(A.c R.i).map_source hp,hx,h₁.symm ▸ R.L.c.map_target hl,hm,(H.c R.j).map_target hw⟩
  · simp only [toCoord,(A.c R.i).left_inv hp,h₂,h₃,h₄,(H.c R.j).right_inv hw]

section
variable [IsTopologicalGroup G]

/-- All the conditions defining the source persist near each of its points. -/
theorem toCoord_local {q : B × E} (hq : q ∈ R.domain) :
    R.domain ∈ 𝓝 q ∧ ContinuousAt R.toCoord q := by
  let p := fun u : B × E => (A.c R.i).symm u.2
  let x := A.π ∘ p
  let g := fun u : B × E => R.M (x u,u.1) * R.C.ρ (p u)
  change q.2 ∈ (A.c R.i).target ∧ x q ∈ R.C.V ∧ (q.1,x q) ∈ R.L.c.source ∧
    (x q,q.1) ∈ R.W ∧ g q ∈ (H.c R.j).source at hq
  obtain ⟨hy,hx,hl,hw,hg⟩ := hq
  have cp : ContinuousAt p q :=
    ((A.c R.i).symm.continuousAt hy).comp (f := Prod.snd) continuousAt_snd
  have cx : ContinuousAt x q := A.cπ.continuousAt.comp cp
  have c₁ : ContinuousAt (fun u => (u.1,x u)) q := continuousAt_fst.prodMk_nhds cx
  have c₂ : ContinuousAt (fun u => (x u,u.1)) q := cx.prodMk_nhds continuousAt_fst
  have cm : ContinuousAt (fun u => R.M (x u,u.1)) q :=
    (R.smooth _ hw).1.comp (f := fun u => (x u,u.1)) c₂
  have cr : ContinuousAt (R.C.ρ ∘ p) q :=
    (R.C.contGroup.continuousAt ((R.C.op.preimage A.cπ).mem_nhds hx)).comp cp
  have cg : ContinuousAt g q := cm.mul cr
  constructor
  · filter_upwards [continuousAt_snd.eventually ((A.c R.i).open_target.eventually_mem hy),
      cx.eventually (R.C.op.eventually_mem hx),c₁.eventually (R.L.c.open_source.eventually_mem hl),
      c₂.eventually (R.op.eventually_mem hw),cg.eventually ((H.c R.j).open_source.eventually_mem hg)]
      with y h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  · have cl : ContinuousAt (fun u => R.L.c (u.1,x u)) q :=
      (R.L.c.continuousAt hl).comp (f := fun u : B × E => (u.1,x u)) c₁
    have ch : ContinuousAt ((H.c R.j) ∘ g) q := ((H.c R.j).continuousAt hg).comp cg
    exact continuousAt_fst.prodMk_nhds ((continuousAt_snd.comp cl).prodMk_nhds ch)

/-- The inverse uses the original section, the inverse gauge and the
continuous principal action, on the indicated open target. -/
theorem fromCoord_local (pr : Principal A D H) {q : B × ℂ × Z} (hq : q ∈ R.image) :
    R.image ∈ 𝓝 q ∧ ContinuousAt R.fromCoord q := by
  let l := fun u : B × ℂ × Z => (u.1,u.2.1)
  let x := fun u => (R.L.c.symm (l u)).2
  let m := fun u : B × ℂ × Z => R.M (x u,u.1)
  let g := fun u : B × ℂ × Z => (m u)⁻¹ * (H.c R.j).symm u.2.2
  let p := fun u => A.R (g u) (R.C.σ (x u))
  change l q ∈ R.L.c.target ∧ q.2.2 ∈ (H.c R.j).target ∧ x q ∈ R.C.V ∧
    (x q,q.1) ∈ R.W ∧ p q ∈ (A.c R.i).source at hq
  obtain ⟨hl,hw,hx,hm,hp⟩ := hq
  have cl : ContinuousAt l q :=
    continuousAt_fst.prodMk_nhds (continuousAt_fst.comp continuousAt_snd)
  have cz : ContinuousAt (fun u : B × ℂ × Z => u.2.2) q :=
    continuousAt_snd.comp continuousAt_snd
  have cx : ContinuousAt x q := continuousAt_snd.comp
    ((R.L.c.symm.continuousAt hl).comp (f := l) cl)
  have c₁ : ContinuousAt (fun u => (x u,u.1)) q := cx.prodMk_nhds continuousAt_fst
  have cm : ContinuousAt m q := (R.smooth _ hm).1.comp (f := fun u => (x u,u.1)) c₁
  have cg : ContinuousAt g q :=
    cm.inv.mul (((H.c R.j).symm.continuousAt hw).comp (f := fun u : B × ℂ × Z => u.2.2) cz)
  have cs : ContinuousAt (R.C.σ ∘ x) q :=
    (R.C.cont.continuousAt (R.C.op.mem_nhds hx)).comp cx
  have cp : ContinuousAt p q :=
    pr.joint.continuousAt.comp (f := fun u => (g u,R.C.σ (x u))) (cg.prodMk_nhds cs)
  constructor
  · filter_upwards [cl.eventually (R.L.c.open_target.eventually_mem hl),
      cz.eventually ((H.c R.j).open_target.eventually_mem hw),cx.eventually (R.C.op.eventually_mem hx),
      c₁.eventually (R.op.eventually_mem hm),cp.eventually ((A.c R.i).open_source.eventually_mem hp)]
      with y h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩
  · exact continuousAt_fst.prodMk_nhds (((A.c R.i).continuousAt hp).comp (f := p) cp)

end

/-- Product coordinates formed using a relative curve chart, an arbitrary
smooth change of frame, and a group chart. -/
def chart (pr : Principal A D H) [IsTopologicalGroup G] : OpenPartialHomeomorph (B × E) (B × ℂ × Z) where
  toFun := R.toCoord
  invFun := R.fromCoord
  source := R.domain
  target := R.image
  map_source' := fun _ h => (R.toCoord_spec h).1
  map_target' := fun _ h => (R.fromCoord_spec h).1
  left_inv' := fun _ h => (R.toCoord_spec h).2
  right_inv' := fun _ h => (R.fromCoord_spec h).2
  open_source := isOpen_iff_mem_nhds.mpr (fun _ h => (R.toCoord_local h).1)
  open_target := isOpen_iff_mem_nhds.mpr (fun _ h => (R.fromCoord_local pr h).1)
  continuousOn_toFun := fun _ h => (R.toCoord_local h).2.continuousWithinAt
  continuousOn_invFun := fun _ h => (R.fromCoord_local pr h).2.continuousWithinAt

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart.Box
end
