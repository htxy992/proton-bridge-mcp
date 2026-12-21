#!/usr/bin/env python3
"""Check the Bridge login and print folders and the newest inbox emails."""

import asyncio
import sys

import server


async def main() -> int:
    print(f"Connecting to Bridge at {server.BRIDGE_HOST}:{server.IMAP_PORT} ({server.IMAP_SECURITY}) ...")
    try:
        info = await server.get_account_info()
    except Exception as exc:
        print(f"Connection failed: {exc}")
        return 1

    print(f"Connected as {info.get('account')}")
    print(f"Inbox: {info.get('inbox_messages', 0)} emails, {info.get('inbox_unread', 0)} unread")
    print(f"Write tools: {'on' if info['write_enabled'] else 'off'}, sending: {'on' if info['send_enabled'] else 'off'}")

    print("\nFolders")
    folders = await server.list_folders()
    for f in folders["folders"]:
        unread = f" ({f['unread']} unread)" if f.get("unread") else ""
        print(f"  {f['name']:<32} {f.get('messages', 0):>6}{unread}")

    print("\nNewest in inbox")
    emails = await server.list_emails("INBOX", limit=8)
    for e in emails["emails"]:
        mark = "*" if e.get("unread") else " "
        print(f" {mark} {e.get('date', ''):<22} {e.get('from', '')[:30]:<30}  {e.get('subject', '')[:60]}")
    if not emails["emails"]:
        print("  (empty)")
    return 0


if __name__ == "__main__":
    if sys.platform == "win32":
        sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(asyncio.run(main()))
