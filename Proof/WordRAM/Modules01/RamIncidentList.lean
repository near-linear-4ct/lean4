import RamChildGroups

namespace DFlat.Ram.Peel
open GraphMinor.Compute Plane Plane.Rotation Plane.Rotation.Laminar

variable {n e f w : ℕ} {G : Rotation n e f} {ds : List (List (Plane.Dart e))}
    {s : State} {o : Ordered G ds s}

noncomputable def PieceLookup.incomingRing (p : PieceLookup o w) : Option (Fin ds.length) := by
  classical
  exact if h : ∃ i, o.tree.child i = p.component then some h.choose else none

theorem PieceLookup.incoming_ring (p : PieceLookup o w) (i : Fin ds.length) :
    p.incomingRing = some i ↔ p.cell.key = some (ringAt ds i) := by
  classical
  have key : p.component = o.tree.child i ↔ p.cell.key = some (ringAt ds i) :=
    ((o.names p.cell p.cellMem p.representative p.owns p.off).2 i).1
  unfold incomingRing
  split
  · rename_i h
    rw [Option.some.injEq,← key]
    exact ⟨fun eq => eq ▸ h.choose_spec.symm,fun eq => o.tree.child_injective (h.choose_spec.trans eq)⟩
  · rename_i h
    exact ⟨fun hn => by contradiction,fun eq => (h ⟨i,(key.mpr eq).symm⟩).elim⟩

theorem PieceLookup.incoming_code (p : PieceLookup o w) :
    (p.view .vertex).parentCode = p.incomingRing.elim 0 (fun i => i.val+1) := by
  classical
  have found := (p.view .vertex).incoming
  have read : (s.arrs 628)[p.component.val]? = some (p.incomingRing.elim 0 (fun i => i.val+1)) := by
    unfold incomingRing
    split
    · rename_i h
      have found := p.owners.incoming h.choose
      exact (congrArg (fun x : Fin (n+1) => (s.arrs 628)[x.val]?) h.choose_spec).symm.trans found
    · rename_i h
      exact p.owners.noIncoming _ (fun i eq => h ⟨i,eq⟩)
  exact Option.some.inj (found.symm.trans read)

noncomputable def PieceLookup.incidentIDs (p : PieceLookup o w) : List (Fin ds.length) :=
  p.incomingRing.toList ++ Buckets.bucket o.tree.parent p.component

theorem PieceLookup.incident_mem (p : PieceLookup o w) (i : Fin ds.length) :
    i ∈ p.incidentIDs ↔ IncidentRing p.cell (ringAt ds i) := by
  rw [incidentIDs,List.mem_append,p.child_bucket,IncidentRing,← p.incoming_ring]
  cases h : p.incomingRing <;> simp [eq_comm]

theorem PieceLookup.incidentIDs_nodup (p : PieceLookup o w) :
    p.incidentIDs.Nodup := by
  unfold incidentIDs
  have nd : (Buckets.bucket o.tree.parent p.component).Nodup :=
    (List.nodup_finRange _).filter _
  cases incoming : p.incomingRing with
  | none => exact nd
  | some i =>
    apply List.nodup_cons.mpr
    refine ⟨fun h => ?_,nd⟩
    have kid := (p.child_bucket i).mp h
    have key := (p.incoming_ring i).mp incoming
    have below := ((o.decomposition.direct p.cell p.cellMem).1 _).mp kid |>.1
    rw [key] at below
    exact o.domains.irrefl _ below

theorem PieceLookup.incident_bound (p : PieceLookup o w) : p.incidentIDs.length ≤ ds.length := by
  simpa using p.incidentIDs_nodup.length_le_card

theorem PieceLookup.incident_complete (p : PieceLookup o w) (i : Label ds) :
    IncidentRing p.cell i ↔ ∃ j ∈ p.incidentIDs, ringAt ds j = i := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp i.property
  let j' : Fin ds.length := ⟨j,hj⟩
  have same : ringAt ds j' = i := Subtype.ext eq
  exact ⟨fun h => ⟨j',(p.incident_mem j').mpr (same.symm ▸ h),same⟩,
    fun ⟨a,mem,eq⟩ => eq ▸ (p.incident_mem a).mp mem⟩

theorem PieceLookup.incident_slot (p : PieceLookup o w) (j : Fin p.incidentIDs.length) :
    (j.val < p.incomingRing.toList.length → p.cell.key = some (ringAt ds (p.incidentIDs.get j))) ∧
    (¬ j.val < p.incomingRing.toList.length → ringAt ds (p.incidentIDs.get j) ∈ p.cell.kids) := by
  constructor
  · intro h
    apply (p.incoming_ring _).mp
    cases hi : p.incomingRing with
    | none => simp [hi] at h
    | some i =>
      have hit : j.val = 0 := by simpa [hi] using h
      congr 1
      change i = (p.incomingRing.toList ++ Buckets.bucket o.tree.parent p.component)[j.val]
      rw [List.getElem_append_left h]
      simp [hit,hi]
  · intro h
    apply (p.child_bucket _).mp
    have hh : p.incomingRing.toList.length ≤ j.val := Nat.le_of_not_gt h
    change (p.incomingRing.toList ++ Buckets.bucket o.tree.parent p.component)[j.val] ∈ _
    rw [List.getElem_append_right hh]
    exact List.getElem_mem _

end DFlat.Ram.Peel
