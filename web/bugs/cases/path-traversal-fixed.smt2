; A sound filter: delete every ".." (not just "../") and reject absolute names.
;
;   name = name.replace("..", "")
;   if name.startswith("/"):
;       raise ValueError("absolute path")
;
; A run of n dots becomes n mod 2 dots, so no ".." can be glued together.
; An absolute name would make os.path.join drop UPLOAD_DIR, so it is rejected.
; Can the cleaned name still leave UPLOAD_DIR?  (unsat = the filter is sound)
(set-logic QF_SLIA)
(declare-const name String)
(define-fun cleaned () String (str.replace_all name ".." ""))
(assert (not (str.prefixof "/" cleaned)))                   ; the new check
(assert (or (str.contains cleaned "..") (str.prefixof "/" cleaned)))
(check-sat)
